bl_info = {
    "name": "WDSRender",
    "author": "Siemen Lens",
    "version": (1, 1, 2),
    "blender": (4, 0, 0),
    "location": "3D Viewport > Sidebar > WDSRender Tab",
    "description": "Package, repath assets, and send projects directly to a WDSRender server.",
    "category": "Render",
}

import bpy
import http.cookiejar
import json
import math
import os
import platform
import re
import shutil
import subprocess
import tempfile
import threading
import urllib.error
import urllib.parse
import urllib.request
import uuid
import zipfile

try:
    import bpy.utils.previews
    _PREVIEWS_AVAILABLE = True
except Exception:
    _PREVIEWS_AVAILABLE = False

_preview_collections = {}

_folder_items_cache = [("NONE", "No Folder", "Do not assign this render to a folder")]

_orig_file_draw = None
_file_menu_hook_active = False

_send_lock = threading.Lock()
_send_state = {
    "running": False,
    "done": False,
    "error": False,
    "progress": 0.0,
    "status": "",
    "result": "",
    "warning": "",
    "warning_details": "",
}


def _build_cpu_icon_pixels(size=32):
    def _hex_rgb(h):
        return (int(h[1:3], 16) / 255.0, int(h[3:5], 16) / 255.0, int(h[5:7], 16) / 255.0)

    def _lerp(c1, c2, t):
        t = max(0.0, min(1.0, t))
        return (c1[0] + (c2[0] - c1[0]) * t, c1[1] + (c2[1] - c1[1]) * t, c1[2] + (c2[2] - c1[2]) * t)

    def _sd_rbox(px, py, cx, cy, hw, hh, r):
        qx, qy = abs(px - cx) - (hw - r), abs(py - cy) - (hh - r)
        return math.hypot(max(qx, 0.0), max(qy, 0.0)) + min(max(qx, qy), 0.0) - r

    def _sd_seg(px, py, ax, ay, bx, by):
        pax, pay, bax, bay = px - ax, py - ay, bx - ax, by - ay
        d = bax * bax + bay * bay
        h = min(1.0, max(0.0, (pax * bax + pay * bay) / d)) if d > 0.0 else 0.0
        return math.hypot(pax - bax * h, pay - bay * h)

    c_a, c_b, ink = _hex_rgb("#2563eb"), _hex_rgb("#38bdf8"), _hex_rgb("#131316")
    cx = cy = (size - 1) / 2.0
    hb, br = (size - 1.5) / 2.0, size * 0.14
    hc, cr, cs = size * 0.205, size * 0.045, size * 0.022
    hk, kr, ks = size * 0.095, size * 0.032, size * 0.021
    poffs = (-size * 0.112, -size * 0.0375, size * 0.0375, size * 0.112)
    pin, pout, pr = hc, size * 0.285, size * 0.017

    pixels = []
    for py in range(size - 1, -1, -1):
        for px in range(size):
            ab = max(0.0, min(1.0, 0.5 - _sd_rbox(px, py, cx, cy, hb, hb, br)))
            if ab <= 0.0:
                pixels.extend((0.0, 0.0, 0.0, 0.0))
                continue
            t = ((px / max(1, size - 1)) * 0.55) + ((1.0 - py / max(1, size - 1)) * 0.45)
            fill = _lerp(c_a, c_b, t)
            di = min(abs(_sd_rbox(px, py, cx, cy, hc, hc, cr)) - cs, abs(_sd_rbox(px, py, cx, cy, hk, hk, kr)) - ks)
            for o in poffs:
                di = min(
                    di,
                    _sd_seg(px, py, cx + o, cy - pin, cx + o, cy - pout) - pr,
                    _sd_seg(px, py, cx + o, cy + pin, cx + o, cy + pout) - pr,
                    _sd_seg(px, py, cx - pin, cy + o, cx - pout, cy + o) - pr,
                    _sd_seg(px, py, cx + pin, cy + o, cx + pout, cy + o) - pr,
                )
            bp = _lerp(fill, ink, max(0.0, min(1.0, 0.5 - di)))
            pixels.extend((bp[0], bp[1], bp[2], ab))
    return pixels


def _init_cpu_icon():
    if not _PREVIEWS_AVAILABLE:
        return
    pcoll = None
    try:
        pcoll = bpy.utils.previews.new()
        icon = pcoll.new("wds_cpu")
        icon.icon_size = (32, 32)
        icon.is_icon_custom = True
        pixels = _build_cpu_icon_pixels(32)
        if len(pixels) == 32 * 32 * 4:
            icon.icon_pixels_float = pixels
            _preview_collections["main"] = pcoll
            return
    except Exception as e:
        print(f"[WDSRender] Custom CPU icon disabled (using fallback): {e}")
    if pcoll is not None:
        try:
            bpy.utils.previews.remove(pcoll)
        except Exception:
            pass


def _get_cpu_icon_kwargs():
    try:
        pcoll = _preview_collections.get("main")
        if pcoll and "wds_cpu" in pcoll:
            icon_id = int(pcoll["wds_cpu"].icon_id)
            if icon_id > 0:
                return {"icon_value": icon_id}
    except Exception:
        pass
    return {"icon": "MEMORY"}


_REPATH_SCRIPT_CODE = r"""import bpy
import json
import os
import re
import shutil
import sys
import uuid

argv = sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else []
orig_dir = argv[0] if len(argv) > 0 else ""
assets_dir = argv[1] if len(argv) > 1 else os.path.join(os.path.dirname(bpy.data.filepath), "assets")
report_path = argv[2] if len(argv) > 2 else ""
os.makedirs(assets_dir, exist_ok=True)

copied_single = {}
copied_seq = {}
missing_files = []
_missing_seen = set()
save_warning = ""


def record_missing(raw_path):
    if not raw_path or raw_path == "<builtin>":
        return
    label = os.path.basename(str(raw_path).replace("\\", "/").rstrip("/")) or str(raw_path)
    if label not in _missing_seen:
        _missing_seen.add(label)
        missing_files.append(label)


def sanitize_name(name):
    stem, ext = os.path.splitext(name)
    stem = re.sub(r'[^A-Za-z0-9._-]+', '_', stem).strip('._') or "asset"
    ext = re.sub(r'[^A-Za-z0-9.]+', '', ext)
    return stem + ext


def resolve_abs(raw_path):
    if not raw_path or raw_path == "<builtin>":
        return ""
    if raw_path.startswith("//"):
        if orig_dir:
            return os.path.normpath(bpy.path.abspath(raw_path, start=orig_dir))
        return os.path.normpath(bpy.path.abspath(raw_path))
    return os.path.normpath(bpy.path.abspath(raw_path))


def copy_single(raw_path):
    abs_p = resolve_abs(raw_path)
    if not abs_p or not os.path.isfile(abs_p):
        record_missing(raw_path)
        return None
    key = os.path.normcase(os.path.abspath(abs_p))
    if key in copied_single:
        return copied_single[key]
    rand_id = uuid.uuid4().hex[:10]
    new_name = f"{rand_id}_{sanitize_name(os.path.basename(abs_p))}"
    dst_p = os.path.join(assets_dir, new_name)
    try:
        shutil.copy2(abs_p, dst_p)
    except Exception:
        record_missing(raw_path)
        return None
    rel = f"//assets/{new_name}"
    copied_single[key] = rel
    return rel


def copy_udim(img):
    raw_path = img.filepath
    abs_p = resolve_abs(raw_path)
    if not abs_p:
        record_missing(raw_path)
        return None
    src_dir = os.path.dirname(abs_p)
    base = os.path.basename(abs_p)
    if not os.path.isdir(src_dir):
        record_missing(raw_path)
        return None

    tile_nums = [str(t.number) for t in img.tiles] if hasattr(img, "tiles") else []
    if not tile_nums:
        tile_nums = ["1001"]

    key = ("UDIM", os.path.normcase(os.path.abspath(abs_p)), tuple(tile_nums))
    if key in copied_seq:
        return copied_seq[key]

    rand_id = uuid.uuid4().hex[:10]
    copied_any = False

    if "<UDIM>" in base:
        template_out = base.replace("<UDIM>", "__UDIM_TOKEN__")
        safe_tpl = sanitize_name(template_out).replace("__UDIM_TOKEN__", "<UDIM>")
        for tn in tile_nums:
            tile_name = base.replace("<UDIM>", tn)
            src_tile = os.path.join(src_dir, tile_name)
            if os.path.isfile(src_tile):
                dst_tile = os.path.join(assets_dir, f"{rand_id}_{safe_tpl.replace('<UDIM>', tn)}")
                try:
                    shutil.copy2(src_tile, dst_tile)
                    copied_any = True
                except Exception:
                    record_missing(tile_name)
            else:
                record_missing(tile_name)
        if copied_any:
            rel = f"//assets/{rand_id}_{safe_tpl}"
            copied_seq[key] = rel
            return rel
        return None
    else:
        m = re.search(r'(?<!\d)(\d{4})(?!\d)', base)
        if m:
            for tn in tile_nums:
                cand_base = base[:m.start(1)] + tn + base[m.end(1):]
                src_tile = os.path.join(src_dir, cand_base)
                if os.path.isfile(src_tile):
                    dst_tile = os.path.join(assets_dir, f"{rand_id}_{sanitize_name(cand_base)}")
                    try:
                        shutil.copy2(src_tile, dst_tile)
                        copied_any = True
                    except Exception:
                        record_missing(cand_base)
                else:
                    record_missing(cand_base)
            if copied_any:
                rel = f"//assets/{rand_id}_{sanitize_name(base)}"
                copied_seq[key] = rel
                return rel
            return None

    return copy_single(raw_path)


def copy_sequence(raw_path):
    abs_p = resolve_abs(raw_path)
    if not abs_p:
        record_missing(raw_path)
        return None
    src_dir = os.path.dirname(abs_p)
    base = os.path.basename(abs_p)
    if not os.path.isdir(src_dir):
        record_missing(raw_path)
        return None

    stem, ext = os.path.splitext(base)
    m = re.match(r'^(.*?)(\d+)(\D*)$', stem)
    if not m:
        return copy_single(raw_path)

    prefix_part, _digits_part, suffix_part = m.groups()
    pattern = re.compile(r'^' + re.escape(prefix_part) + r'(\d+)' + re.escape(suffix_part) + re.escape(ext) + r'$')
    key = ("SEQ", os.path.normcase(os.path.abspath(src_dir)), prefix_part, suffix_part, ext)
    if key in copied_seq:
        return f"//assets/{copied_seq[key]}_{sanitize_name(base)}"

    rand_id = uuid.uuid4().hex[:10]
    found = False
    try:
        entries = os.listdir(src_dir)
    except Exception:
        record_missing(raw_path)
        return None

    for fn in entries:
        if pattern.match(fn):
            src_f = os.path.join(src_dir, fn)
            if os.path.isfile(src_f):
                try:
                    shutil.copy2(src_f, os.path.join(assets_dir, f"{rand_id}_{sanitize_name(fn)}"))
                    found = True
                except Exception:
                    record_missing(fn)
    if found:
        copied_seq[key] = rand_id
        return f"//assets/{rand_id}_{sanitize_name(base)}"
    record_missing(raw_path)
    return None


def copy_point_cache(pc):
    if not pc or not getattr(pc, "use_external", False) or not getattr(pc, "filepath", ""):
        return
    abs_pc = resolve_abs(pc.filepath)
    if not abs_pc or not os.path.isdir(abs_pc):
        record_missing(pc.filepath)
        return
    try:
        entries = os.listdir(abs_pc)
    except Exception:
        record_missing(pc.filepath)
        return

    rand_pc = f"pc_{uuid.uuid4().hex[:8]}"
    orig_pc_name = pc.name or ""
    moved_any = False
    for fn in entries:
        if fn.lower().endswith(".bphys"):
            if not orig_pc_name or fn.startswith(orig_pc_name + "_"):
                suffix = fn[len(orig_pc_name):] if orig_pc_name else ("_" + fn)
                try:
                    shutil.copy2(os.path.join(abs_pc, fn), os.path.join(assets_dir, rand_pc + suffix))
                    moved_any = True
                except Exception:
                    record_missing(fn)
    if moved_any:
        pc.name = rand_pc
        pc.filepath = "//assets/"
    else:
        record_missing(pc.filepath)


# 1. Images
for img in bpy.data.images:
    if getattr(img, "source", "") in ("GENERATED", "VIEWER"):
        continue
    if getattr(img, "packed_file", None) is not None:
        continue
    if hasattr(img, "packed_files") and len(img.packed_files) > 0:
        continue
    if not img.filepath:
        continue
    if img.source == "TILED":
        new_rel = copy_udim(img)
    elif img.source == "SEQUENCE":
        new_rel = copy_sequence(img.filepath)
    else:
        new_rel = copy_single(img.filepath)
    if new_rel:
        img.filepath = new_rel

# 2. Cache Files (Alembic / USD)
for cf in bpy.data.cache_files:
    if not cf.filepath:
        continue
    if getattr(cf, "is_sequence", False):
        new_rel = copy_sequence(cf.filepath)
    else:
        new_rel = copy_single(cf.filepath)
    if new_rel:
        cf.filepath = new_rel

# 3. Volumes (OpenVDB)
for vol in bpy.data.volumes:
    if not vol.filepath:
        continue
    if getattr(vol, "is_sequence", False):
        new_rel = copy_sequence(vol.filepath)
    else:
        new_rel = copy_single(vol.filepath)
    if new_rel:
        vol.filepath = new_rel

# 4. Movie Clips
for mc in bpy.data.movieclips:
    if not mc.filepath:
        continue
    if getattr(mc, "source", "") == "SEQUENCE":
        new_rel = copy_sequence(mc.filepath)
    else:
        new_rel = copy_single(mc.filepath)
    if new_rel:
        mc.filepath = new_rel

# 5. Sounds
for snd in bpy.data.sounds:
    if getattr(snd, "packed_file", None) is not None or not snd.filepath:
        continue
    new_rel = copy_single(snd.filepath)
    if new_rel:
        snd.filepath = new_rel

# 6. Fonts
for fnt in bpy.data.fonts:
    if getattr(fnt, "packed_file", None) is not None or not fnt.filepath or fnt.filepath == "<builtin>":
        continue
    new_rel = copy_single(fnt.filepath)
    if new_rel:
        fnt.filepath = new_rel

# 7. Linked Libraries
for lib in bpy.data.libraries:
    if not lib.filepath:
        continue
    new_rel = copy_single(lib.filepath)
    if new_rel:
        lib.filepath = new_rel

# 8. Object Modifiers & External Point Caches
for obj in bpy.data.objects:
    for mod in obj.modifiers:
        if mod.type == "MESH_CACHE" and getattr(mod, "filepath", ""):
            new_rel = copy_single(mod.filepath)
            if new_rel:
                mod.filepath = new_rel
        copy_point_cache(getattr(mod, "point_cache", None))
    for psys in obj.particle_systems:
        caches = getattr(psys, "point_caches", None) or [getattr(psys, "point_cache", None)]
        for pc in caches:
            copy_point_cache(pc)

# 9. Video Sequencer Strips
for sc in bpy.data.scenes:
    seq_ed = getattr(sc, "sequence_editor", None)
    if not seq_ed:
        continue
    strips = getattr(seq_ed, "sequences_all", getattr(seq_ed, "strips_all", []))
    for st in strips:
        stype = getattr(st, "type", "")
        if stype == "MOVIE" and getattr(st, "filepath", ""):
            new_rel = copy_single(st.filepath)
            if new_rel:
                st.filepath = new_rel
        elif stype == "IMAGE" and getattr(st, "directory", ""):
            abs_dir = resolve_abs(st.directory)
            if abs_dir and os.path.isdir(abs_dir):
                for el in getattr(st, "elements", []):
                    src_el = os.path.join(abs_dir, el.filename)
                    if os.path.isfile(src_el):
                        rand_id = uuid.uuid4().hex[:10]
                        new_fn = f"{rand_id}_{sanitize_name(el.filename)}"
                        try:
                            shutil.copy2(src_el, os.path.join(assets_dir, new_fn))
                            el.filename = new_fn
                        except Exception:
                            record_missing(el.filename)
                    else:
                        record_missing(el.filename)
                st.directory = "//assets/"
            else:
                record_missing(st.directory)

# Disable autopack on the isolated copy so missing files never block saving
try:
    if hasattr(bpy.data, "use_autopack"):
        bpy.data.use_autopack = False
except Exception:
    pass

try:
    bpy.ops.wm.save_mainfile()
except Exception as exc:
    save_warning = str(exc).strip()

if report_path:
    try:
        with open(report_path, "w", encoding="utf-8") as rf:
            json.dump({"missing": missing_files, "save_warning": save_warning}, rf)
    except Exception:
        pass

print("--- WDSRENDER REPATH COMPLETE ---")
"""


def _normalize_server_url(raw_url):
    u = (raw_url or "").strip()
    if not u:
        return ""
    if not re.match(r'^https?://', u, re.IGNORECASE):
        u = "http://" + u
    parsed = urllib.parse.urlparse(u)
    host = parsed.netloc
    if host and ":" not in host:
        host = f"{host}:9000"
    return f"{parsed.scheme}://{host}".rstrip("/")


def _set_cached_folders(folders_list):
    global _folder_items_cache
    new_items = [("NONE", "No Folder", "Do not assign this render to a folder")]
    if isinstance(folders_list, list):
        for f in folders_list:
            if isinstance(f, dict) and f.get("id") and f.get("name"):
                new_items.append((str(f["id"]), str(f["name"]), f"Assign render to '{f['name']}'"))
    _folder_items_cache = new_items


def _get_folder_items(self, context):
    return _folder_items_cache


def _get_prefs_holder(context):
    addon = context.preferences.addons.get(__name__)
    if addon and addon.preferences:
        return addon.preferences
    if __package__:
        addon = context.preferences.addons.get(__package__)
        if addon and addon.preferences:
            return addon.preferences
    return context.scene


def _get_pin_visible(self):
    return self.server_pin


def _set_pin_visible(self, value):
    self.server_pin = value


def _make_authenticated_opener(base_url, pin):
    cj = http.cookiejar.CookieJar()
    opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(cj))
    opener.addheaders = [("User-Agent", "WDSRenderBlenderAddon/1.0")]

    login_data = urllib.parse.urlencode({"pin": pin or ""}).encode("utf-8")
    login_req = urllib.request.Request(
        f"{base_url}/",
        data=login_data,
        headers={"Content-Type": "application/x-www-form-urlencoded"},
        method="POST",
    )
    with opener.open(login_req, timeout=10) as resp:
        resp.read()

    verify_req = urllib.request.Request(f"{base_url}/api/folders", method="GET")
    try:
        with opener.open(verify_req, timeout=10) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            return opener, (json.loads(raw) if raw else {})
    except urllib.error.HTTPError as e:
        if e.code == 401:
            raise RuntimeError("Invalid Server Password / PIN.")
        raise RuntimeError(f"Server error HTTP {e.code}")


def _api_get_json(opener, base_url, endpoint, timeout=15):
    req = urllib.request.Request(f"{base_url}{endpoint}", method="GET")
    with opener.open(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8", errors="replace")
        return json.loads(raw) if raw else {}


def _api_post_json(opener, base_url, endpoint, payload, timeout=20):
    data = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        f"{base_url}{endpoint}",
        data=data,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    with opener.open(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8", errors="replace")
        return json.loads(raw) if raw else {}


class _ProgressFileReader:
    def __init__(self, path, total_size, on_progress):
        self._f = open(path, "rb")
        self._total = max(1, int(total_size))
        self._sent = 0
        self._on_progress = on_progress

    def read(self, size=-1):
        chunk = self._f.read(size)
        if chunk:
            self._sent += len(chunk)
            self._on_progress(self._sent, self._total)
        return chunk

    def close(self):
        try:
            self._f.close()
        except Exception:
            pass


def _upload_zip_streaming(opener, base_url, zip_path, upload_name, analyze, folders_list, on_progress):
    boundary = f"----WDSBlenderAddon{uuid.uuid4().hex}"
    tmp_dir = os.path.dirname(zip_path)
    multipart_path = os.path.join(tmp_dir, f"upload_{uuid.uuid4().hex}.bin")

    try:
        with open(multipart_path, "wb") as out:
            for k, v in (
                ("analyze", "true" if analyze else "false"),
                ("folders", json.dumps(folders_list or [])),
            ):
                out.write(f"--{boundary}\r\n".encode("utf-8"))
                out.write(f'Content-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode("utf-8"))

            out.write(f"--{boundary}\r\n".encode("utf-8"))
            out.write(
                f'Content-Disposition: form-data; name="file"; filename="{upload_name}"\r\n'.encode("utf-8")
            )
            out.write(b"Content-Type: application/zip\r\n\r\n")
            with open(zip_path, "rb") as zf:
                while True:
                    buf = zf.read(1024 * 1024)
                    if not buf:
                        break
                    out.write(buf)
            out.write(b"\r\n")
            out.write(f"--{boundary}--\r\n".encode("utf-8"))

        total_size = os.path.getsize(multipart_path)
        reader = _ProgressFileReader(multipart_path, total_size, on_progress)
        try:
            req = urllib.request.Request(
                f"{base_url}/api/upload",
                data=reader,
                headers={
                    "Content-Type": f"multipart/form-data; boundary={boundary}",
                    "Content-Length": str(total_size),
                },
                method="POST",
            )
            with opener.open(req, timeout=600) as resp:
                raw = resp.read().decode("utf-8", errors="replace")
                return json.loads(raw) if raw else {}
        finally:
            reader.close()
    finally:
        if os.path.exists(multipart_path):
            try:
                os.remove(multipart_path)
            except OSError:
                pass


class WDSRenderPreferences(bpy.types.AddonPreferences):
    bl_idname = __name__

    server_url: bpy.props.StringProperty(
        name="Server IP",
        description="WDSRender server IP:Port (e.g. 192.168.1.50:9000)",
        default="127.0.0.1:9000",
    )
    server_pin: bpy.props.StringProperty(
        name="Password",
        description="Access PIN / Password configured on the WDSRender server",
        default="",
        subtype='PASSWORD',
    )
    server_pin_visible: bpy.props.StringProperty(
        name="Password",
        description="Access PIN / Password configured on the WDSRender server",
        get=_get_pin_visible,
        set=_set_pin_visible,
    )
    show_pin: bpy.props.BoolProperty(
        name="Show Password",
        description="Show or hide the server password",
        default=False,
    )
    cached_folders_json: bpy.props.StringProperty(
        name="Cached Folders",
        default="[]",
    )


class WDS_OT_OpenDashboard(bpy.types.Operator):
    bl_idname = "wdsrender.open_dashboard"
    bl_label = "Open Web Dashboard"
    bl_description = "Open the WDSRender web dashboard in your default browser"

    def execute(self, context):
        prefs = _get_prefs_holder(context)
        base_url = _normalize_server_url(prefs.server_url)
        if not base_url:
            context.scene.wds_last_error = True
            context.scene.wds_last_result = "Please enter a valid Server IP."
            context.scene.wds_last_warning = ""
            context.scene.wds_last_warning_details = ""
            self.report({'ERROR'}, context.scene.wds_last_result)
            return {'CANCELLED'}
        bpy.ops.wm.url_open(url=base_url)
        return {'FINISHED'}


class WDS_OT_SyncFolders(bpy.types.Operator):
    bl_idname = "wdsrender.sync_folders"
    bl_label = "Sync Folders"
    bl_description = "Sync available project folders from the WDSRender server"

    def execute(self, context):
        prefs = _get_prefs_holder(context)
        scene = context.scene
        base_url = _normalize_server_url(prefs.server_url)
        if not base_url:
            scene.wds_last_error = True
            scene.wds_last_result = "Please enter a valid Server IP."
            scene.wds_last_warning = ""
            scene.wds_last_warning_details = ""
            self.report({'ERROR'}, scene.wds_last_result)
            return {'CANCELLED'}

        try:
            opener, data = _make_authenticated_opener(base_url, prefs.server_pin)
            if "folders" not in data:
                data = _api_get_json(opener, base_url, "/api/folders")
            folders = data.get("folders", [])
            _set_cached_folders(folders)
            prefs.cached_folders_json = json.dumps(folders)

            valid_ids = {item[0] for item in _folder_items_cache}
            if scene.wds_folder not in valid_ids:
                scene.wds_folder = "NONE"

            scene.wds_last_error = False
            scene.wds_last_result = f"Synced {len(folders)} folder(s) from server."
            scene.wds_last_warning = ""
            scene.wds_last_warning_details = ""
            self.report({'INFO'}, scene.wds_last_result)
            return {'FINISHED'}
        except Exception as e:
            scene.wds_last_error = True
            scene.wds_last_result = f"Sync failed: {e}"
            scene.wds_last_warning = ""
            scene.wds_last_warning_details = ""
            self.report({'ERROR'}, scene.wds_last_result)
            return {'CANCELLED'}


class WDS_OT_UseCurrentFrame(bpy.types.Operator):
    bl_idname = "wdsrender.use_current_frame"
    bl_label = "Current"
    bl_description = "Set the custom frame number to the current timeline frame"

    def execute(self, context):
        context.scene.wds_single_frame = context.scene.frame_current
        return {'FINISHED'}


class WDS_OT_SendProject(bpy.types.Operator):
    bl_idname = "wdsrender.send_project"
    bl_label = "Send to WDSRender"
    bl_description = "Autosave, pack associated assets with randomized names into a zip, and send to WDSRender"

    _timer = None

    def _set_progress(self, status=None, progress=None):
        with _send_lock:
            if status is not None:
                _send_state["status"] = status
            if progress is not None:
                _send_state["progress"] = float(progress)

    def _worker(self, params):
        tmp_root = params["tmp_root"]
        pkg_dir = params["pkg_dir"]
        assets_dir = params["assets_dir"]
        staged_blend = params["staged_blend"]
        orig_dir = params["orig_dir"]
        zip_name = params["zip_name"]
        base_url = params["base_url"]
        pin = params["pin"]
        analyze = params["analyze"]
        is_anim = params["is_anim"]
        single_frame = params["single_frame"]
        timeout_min = params["timeout_min"]
        restart_per_frame = params["restart_per_frame"]
        redirect_fon = params["redirect_fon"]
        auto_start = params["auto_start"]
        priority = params["priority"]
        folder_id = params["folder_id"]
        blender_exe = params["blender_exe"]
        warnings_list = list(params.get("initial_warnings", []))
        missing_files = []

        try:
            self._set_progress("Collecting & repathing assets...", 10.0)
            repath_py = os.path.join(tmp_root, "repath_assets.py")
            report_json = os.path.join(tmp_root, "repath_report.json")
            with open(repath_py, "w", encoding="utf-8") as f:
                f.write(_REPATH_SCRIPT_CODE)

            kwargs = {"creationflags": 0x08000000} if platform.system() == "Windows" else {}
            proc = subprocess.run(
                [blender_exe, "-b", staged_blend, "-P", repath_py, "--", orig_dir, assets_dir, report_json],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                **kwargs,
            )

            if os.path.isfile(report_json):
                try:
                    with open(report_json, "r", encoding="utf-8") as rf:
                        rep = json.load(rf)
                    if isinstance(rep.get("missing"), list):
                        missing_files = [str(m) for m in rep["missing"] if m]
                    if rep.get("save_warning"):
                        warnings_list.append("Staged save had warnings; continued.")
                        print(f"[WDSRender] Staged save warning: {rep['save_warning']}")
                except Exception:
                    pass

            if proc.returncode != 0:
                if os.path.isfile(staged_blend) and os.path.getsize(staged_blend) > 0:
                    warnings_list.append("Asset repath reported warnings; sent available files.")
                    tail = "\n".join((proc.stdout or "").splitlines()[-6:])
                    print(f"[WDSRender] Repath exited {proc.returncode}: {tail}")
                else:
                    tail = "\n".join((proc.stdout or "").splitlines()[-6:])
                    raise RuntimeError(f"Asset repath failed (code {proc.returncode}): {tail}")

            self._set_progress("Creating project ZIP...", 25.0)
            zip_path = os.path.join(tmp_root, zip_name)
            file_entries = []
            for root, _, files in os.walk(pkg_dir):
                for fn in files:
                    if fn.lower().endswith((".blend1", ".blend2")):
                        continue
                    full = os.path.join(root, fn)
                    arc = os.path.relpath(full, pkg_dir)
                    file_entries.append((full, arc))

            total_files = max(1, len(file_entries))
            with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as zf:
                for idx, (full, arc) in enumerate(file_entries, 1):
                    zf.write(full, arc)
                    pct = 25.0 + (idx / total_files) * 20.0
                    self._set_progress(f"Zipping ({idx}/{total_files} files)...", pct)

            self._set_progress("Connecting to WDSRender server...", 46.0)
            opener, _ = _make_authenticated_opener(base_url, pin)

            folders_payload = [folder_id] if (folder_id and folder_id != "NONE") else []

            def _on_upload_prog(sent, total):
                pct = 46.0 + (sent / max(1, total)) * 44.0
                mb_sent = sent / (1024 * 1024)
                mb_tot = total / (1024 * 1024)
                self._set_progress(f"Uploading ZIP ({mb_sent:.1f}/{mb_tot:.1f} MB)...", pct)

            up_res = _upload_zip_streaming(
                opener, base_url, zip_path, zip_name, analyze, folders_payload, _on_upload_prog
            )
            if not up_res.get("success") or not up_res.get("job"):
                raise RuntimeError(up_res.get("error") or "Server rejected upload.")

            job_id = up_res["job"]["id"]

            self._set_progress("Applying render settings...", 92.0)
            settings_patch = {
                "is_animation": bool(is_anim),
                "timeout_min": int(timeout_min),
                "restart_per_frame": bool(restart_per_frame),
                "redirect_fon": bool(redirect_fon),
            }
            if not is_anim:
                settings_patch["start_frame"] = int(single_frame)
                settings_patch["end_frame"] = int(single_frame)
            _api_post_json(opener, base_url, "/api/update_settings", {"id": job_id, "settings": settings_patch})

            if priority:
                self._set_progress("Setting queue priority...", 95.0)
                st_res = _api_get_json(opener, base_url, "/api/status")
                jobs = st_res.get("jobs", [])
                order = [j["id"] for j in jobs if j.get("id") and j["id"] != job_id]
                rendering_idx = next(
                    (i for i, jid in enumerate(order)
                     if next((x.get("status") for x in jobs if x.get("id") == jid), "") == "rendering"),
                    None,
                )
                if rendering_idx is not None:
                    order.insert(rendering_idx, job_id)
                else:
                    order.insert(0, job_id)
                _api_post_json(opener, base_url, "/api/reorder_queue", {"order": order})

            if auto_start:
                self._set_progress("Starting render on server...", 98.0)
                _api_post_json(opener, base_url, "/api/queue_action", {"action": "render_single", "id": job_id})

            warn_summary = ""
            detail_lines = []
            if warnings_list and missing_files:
                warn_summary = f"Sent with warnings ({len(missing_files)} missing)"
                detail_lines.append(f"• {warnings_list[0]}")
            elif missing_files:
                warn_summary = f"{len(missing_files)} missing file(s) skipped"
            elif warnings_list:
                warn_summary = warnings_list[0]

            max_items = 4
            for fn in missing_files[:max_items]:
                detail_lines.append(f"• {fn}")
            if len(missing_files) > max_items:
                detail_lines.append(f"... and {len(missing_files) - max_items} more")

            with _send_lock:
                _send_state["progress"] = 100.0
                _send_state["status"] = "Completed"
                _send_state["result"] = f"Sent {zip_name} (Job ID: {job_id})"
                _send_state["warning"] = warn_summary
                _send_state["warning_details"] = "\n".join(detail_lines)
                _send_state["error"] = False
                _send_state["done"] = True
                _send_state["running"] = False

        except Exception as exc:
            with _send_lock:
                _send_state["status"] = "Failed"
                _send_state["result"] = str(exc)
                _send_state["warning"] = ""
                _send_state["warning_details"] = ""
                _send_state["error"] = True
                _send_state["done"] = True
                _send_state["running"] = False
        finally:
            try:
                shutil.rmtree(tmp_root, ignore_errors=True)
            except Exception:
                pass

    def execute(self, context):
        with _send_lock:
            if _send_state["running"]:
                self.report({'WARNING'}, "Already sending a project.")
                return {'CANCELLED'}

        scene = context.scene
        prefs = _get_prefs_holder(context)
        base_url = _normalize_server_url(prefs.server_url)
        if not base_url:
            scene.wds_last_error = True
            scene.wds_last_result = "Please enter a valid Server IP."
            scene.wds_last_warning = ""
            scene.wds_last_warning_details = ""
            self.report({'ERROR'}, scene.wds_last_result)
            return {'CANCELLED'}

        initial_warnings = []

        if bpy.data.filepath:
            try:
                bpy.ops.wm.save_mainfile()
            except Exception as e:
                err_txt = str(e).strip()
                print(f"[WDSRender] Autosave warning (continuing): {err_txt}")
                if "not found" in err_txt.lower() or "missing" in err_txt.lower() or "pack" in err_txt.lower():
                    initial_warnings.append("Autosave skipped missing files.")
                else:
                    initial_warnings.append("Autosave failed; sent available files.")

        tmp_root = tempfile.mkdtemp(prefix="wdsrender_pkg_")
        pkg_dir = os.path.join(tmp_root, "package")
        assets_dir = os.path.join(pkg_dir, "assets")
        os.makedirs(assets_dir, exist_ok=True)

        orig_filepath = bpy.data.filepath
        orig_dir = os.path.dirname(orig_filepath) if orig_filepath else ""
        blend_name = os.path.basename(orig_filepath) if orig_filepath else f"{re.sub(r'[^A-Za-z0-9_-]+', '_', scene.name) or 'scene'}.blend"
        stem = os.path.splitext(blend_name)[0]
        zip_name = f"{stem}.zip"
        staged_blend = os.path.join(pkg_dir, blend_name)

        try:
            bpy.ops.wm.save_as_mainfile(filepath=staged_blend, copy=True)
        except Exception as e:
            if not (os.path.isfile(staged_blend) and os.path.getsize(staged_blend) > 0):
                shutil.rmtree(tmp_root, ignore_errors=True)
                scene.wds_last_error = True
                scene.wds_last_result = f"Failed to snapshot .blend: {e}"
                scene.wds_last_warning = ""
                scene.wds_last_warning_details = ""
                self.report({'ERROR'}, scene.wds_last_result)
                return {'CANCELLED'}
            print(f"[WDSRender] Snapshot warning (continuing): {e}")
            if not initial_warnings:
                initial_warnings.append("Snapshot had missing file warnings.")

        with _send_lock:
            _send_state["running"] = True
            _send_state["done"] = False
            _send_state["error"] = False
            _send_state["progress"] = 2.0
            _send_state["status"] = "Staged copy..."
            _send_state["result"] = ""
            _send_state["warning"] = ""
            _send_state["warning_details"] = ""

        scene.wds_is_sending = True
        scene.wds_status_message = "Staged copy..."
        scene.wds_progress = 2.0
        scene.wds_last_warning = ""
        scene.wds_last_warning_details = ""

        target_single_frame = scene.frame_current if scene.wds_frame_mode == 'CURRENT' else scene.wds_single_frame

        params = {
            "tmp_root": tmp_root,
            "pkg_dir": pkg_dir,
            "assets_dir": assets_dir,
            "staged_blend": staged_blend,
            "orig_dir": orig_dir,
            "zip_name": zip_name,
            "base_url": base_url,
            "pin": prefs.server_pin,
            "analyze": scene.wds_analyze_project,
            "is_anim": scene.wds_render_animation,
            "single_frame": target_single_frame,
            "timeout_min": scene.wds_timeout_min,
            "restart_per_frame": scene.wds_restart_per_frame,
            "redirect_fon": scene.wds_redirect_fon,
            "auto_start": scene.wds_auto_start,
            "priority": scene.wds_priority,
            "folder_id": scene.wds_folder,
            "blender_exe": bpy.app.binary_path,
            "initial_warnings": initial_warnings,
        }

        threading.Thread(target=self._worker, args=(params,), daemon=True).start()
        wm = context.window_manager
        self._timer = wm.event_timer_add(0.15, window=context.window)
        wm.modal_handler_add(self)
        return {'RUNNING_MODAL'}

    def modal(self, context, event):
        if event.type != 'TIMER':
            return {'PASS_THROUGH'}

        scene = context.scene
        with _send_lock:
            done = _send_state["done"]
            err = _send_state["error"]
            prog = _send_state["progress"]
            status = _send_state["status"]
            result = _send_state["result"]
            warn = _send_state["warning"]
            warn_details = _send_state["warning_details"]

        scene.wds_status_message = status
        scene.wds_progress = prog

        for window in context.window_manager.windows:
            for area in window.screen.areas:
                if area.type in ('VIEW_3D', 'PROPERTIES'):
                    area.tag_redraw()

        if done:
            if self._timer is not None:
                context.window_manager.event_timer_remove(self._timer)
                self._timer = None
            scene.wds_is_sending = False
            scene.wds_last_error = err
            scene.wds_last_result = result
            scene.wds_last_warning = warn
            scene.wds_last_warning_details = warn_details
            if err:
                self.report({'ERROR'}, result)
            elif warn:
                self.report({'WARNING'}, f"{result} ({warn})")
            else:
                self.report({'INFO'}, result)
            return {'FINISHED'}

        return {'RUNNING_MODAL'}


def _draw_settings_boxes(layout, scene, collapsible=True):
    proj_box = layout.box()
    if collapsible:
        p_icon = 'TRIA_RIGHT' if scene.wds_collapse_project else 'TRIA_DOWN'
        proj_box.prop(scene, "wds_collapse_project", text="Project Settings", icon=p_icon, emboss=False)
        show_proj = not scene.wds_collapse_project
    else:
        proj_box.label(text="Project Settings", icon='PREFERENCES')
        show_proj = True

    if show_proj:
        mode_box = proj_box.box()
        mrow = mode_box.row(align=True)
        mrow.prop(scene, "wds_render_animation", text="Render Animation")
        rsub = mrow.row()
        rsub.alignment = 'RIGHT'
        rsub.enabled = False
        if scene.wds_render_animation:
            rsub.label(text=f"{scene.frame_start}–{scene.frame_end}")
        else:
            rsub.label(text="Single Frame")
            fcol = mode_box.column(align=True)
            fcol.row(align=True).prop(scene, "wds_frame_mode", expand=True)
            if scene.wds_frame_mode == 'CURRENT':
                f_info = fcol.row(align=True)
                f_info.enabled = False
                f_info.label(text=f"Will render frame {scene.frame_current}", icon='TIME')
            else:
                f_row = fcol.row(align=True)
                f_row.prop(scene, "wds_single_frame", text="Frame")
                f_row.operator("wdsrender.use_current_frame", text="", icon='TIME')

        opts_col = proj_box.column(align=True)
        opts_col.prop(scene, "wds_timeout_min")
        opts_col.prop(scene, "wds_restart_per_frame")
        opts_col.prop(scene, "wds_redirect_fon")

    queue_box = layout.box()
    if collapsible:
        q_icon = 'TRIA_RIGHT' if scene.wds_collapse_queue else 'TRIA_DOWN'
        queue_box.prop(scene, "wds_collapse_queue", text="Queue Options", icon=q_icon, emboss=False)
        show_queue = not scene.wds_collapse_queue
    else:
        queue_box.label(text="Queue Options", icon='LINENUMBERS_ON')
        show_queue = True

    if show_queue:
        col = queue_box.column(align=True)
        col.prop(scene, "wds_analyze_project")
        col.prop(scene, "wds_auto_start")
        col.prop(scene, "wds_priority")
        fld_row = col.row(align=True)
        fld_row.prop(scene, "wds_folder", text="Folder")
        fld_row.operator("wdsrender.sync_folders", text="Sync Folders", icon='FILE_REFRESH')


class WDS_OT_QuickSendDialog(bpy.types.Operator):
    bl_idname = "wdsrender.quick_send_menu"
    bl_label = "WDSRender"
    bl_description = "Quick settings and send project to WDSRender"

    def invoke(self, context, event):
        wm = context.window_manager
        if bpy.app.version >= (4, 1, 0):
            try:
                return wm.invoke_props_dialog(
                    self,
                    width=360,
                    title="WDSRender",
                    confirm_text="Send to WDSRender",
                )
            except TypeError:
                pass
        return wm.invoke_props_dialog(self, width=360)

    def draw(self, context):
        layout = self.layout
        scene = context.scene

        if bpy.app.version < (4, 1, 0):
            header_box = layout.box()
            hrow = header_box.row()
            hrow.alignment = 'CENTER'
            hrow.label(text="WDSRender", **_get_cpu_icon_kwargs())

        _draw_settings_boxes(layout, scene, collapsible=False)

        if scene.wds_is_sending:
            sbox = layout.box()
            col = sbox.column(align=True)
            col.label(text=scene.wds_status_message, icon='INFO')
            col.prop(scene, "wds_progress", text="Progress", slider=True)

    def execute(self, context):
        if context.scene.wds_is_sending:
            self.report({'WARNING'}, "Already sending a project.")
            return {'CANCELLED'}
        res = bpy.ops.wdsrender.send_project('INVOKE_DEFAULT')
        return {'CANCELLED'} if res == {'CANCELLED'} else {'FINISHED'}


def _draw_wdsrender_panel(layout, context):
    scene = context.scene
    prefs = _get_prefs_holder(context)

    header_box = layout.box()
    hrow = header_box.row()
    hrow.alignment = 'CENTER'
    hrow.label(text="WDSRender", **_get_cpu_icon_kwargs())

    conn_box = layout.box()
    col = conn_box.column(align=True)
    col.label(text="Server Connection", icon='WORLD')
    col.prop(prefs, "server_url", text="Server IP")
    pw_row = col.row(align=True)
    if prefs.show_pin:
        pw_row.prop(prefs, "server_pin_visible", text="Password")
    else:
        pw_row.prop(prefs, "server_pin", text="Password")
    pw_row.prop(prefs, "show_pin", text="", icon='HIDE_OFF' if prefs.show_pin else 'HIDE_ON', toggle=True)

    _draw_settings_boxes(layout, scene, collapsible=True)

    if scene.wds_is_sending:
        sbox = layout.box()
        col = sbox.column(align=True)
        col.label(text=scene.wds_status_message, icon='INFO')
        col.prop(scene, "wds_progress", text="Progress", slider=True)
    elif scene.wds_last_result:
        rbox = layout.box()
        if scene.wds_last_error:
            rbox.alert = True
        rbox.label(text=scene.wds_last_result, icon='ERROR' if scene.wds_last_error else 'CHECKMARK')
        if (not scene.wds_last_error) and scene.wds_last_warning:
            wbox = layout.box()
            wbox.alert = True
            wcol = wbox.column(align=True)
            wcol.label(text=scene.wds_last_warning, icon='ERROR')
            if scene.wds_last_warning_details:
                for line in scene.wds_last_warning_details.splitlines():
                    if line.strip():
                        wcol.label(text=line.strip())

    layout.separator(factor=0.35)
    send_row = layout.row()
    send_row.scale_y = 1.8
    send_row.alert = True
    send_row.enabled = not scene.wds_is_sending
    send_row.operator(
        "wdsrender.send_project",
        text="Sending..." if scene.wds_is_sending else "Send to WDSRender",
        icon='EXPORT',
    )
    layout.separator(factor=0.2)
    layout.operator("wdsrender.open_dashboard", text="Open Web Dashboard", icon='URL')


def _draw_quick_send_menu_item(layout):
    prev_ctx = layout.operator_context
    layout.operator_context = 'INVOKE_DEFAULT'
    try:
        layout.operator(
            "wdsrender.quick_send_menu",
            text="Send to WDSRender...",
            **_get_cpu_icon_kwargs(),
        )
    finally:
        layout.operator_context = prev_ctx


def _draw_render_menu(self, context):
    layout = self.layout
    layout.separator()
    _draw_quick_send_menu_item(layout)


class _TopbarFileLayoutProxy:
    __slots__ = ("_layout", "_inserted")

    def __init__(self, layout):
        object.__setattr__(self, "_layout", layout)
        object.__setattr__(self, "_inserted", False)

    def __getattr__(self, name):
        return getattr(object.__getattribute__(self, "_layout"), name)

    def __setattr__(self, name, value):
        setattr(object.__getattribute__(self, "_layout"), name, value)

    def menu(self, menu, *args, **kwargs):
        layout = object.__getattribute__(self, "_layout")
        res = layout.menu(menu, *args, **kwargs)
        if not object.__getattribute__(self, "_inserted") and menu == "TOPBAR_MT_file_export":
            object.__setattr__(self, "_inserted", True)
            _draw_quick_send_menu_item(layout)
        return res


class _TopbarFileMenuProxy:
    __slots__ = ("_menu", "_layout_proxy")

    def __init__(self, menu, layout_proxy):
        object.__setattr__(self, "_menu", menu)
        object.__setattr__(self, "_layout_proxy", layout_proxy)

    @property
    def layout(self):
        return object.__getattribute__(self, "_layout_proxy")

    def __getattr__(self, name):
        return getattr(object.__getattribute__(self, "_menu"), name)


def _wrapped_file_draw(self, context):
    if _orig_file_draw is None:
        return
    if not _file_menu_hook_active:
        return _orig_file_draw(self, context)

    layout_proxy = _TopbarFileLayoutProxy(self.layout)
    menu_proxy = _TopbarFileMenuProxy(self, layout_proxy)
    try:
        _orig_file_draw(menu_proxy, context)
    except Exception:
        _orig_file_draw(self, context)
    if not object.__getattribute__(layout_proxy, "_inserted"):
        self.layout.separator()
        _draw_quick_send_menu_item(self.layout)


class WDS_PT_SidebarPanel(bpy.types.Panel):
    bl_label = "WDSRender"
    bl_idname = "WDSRENDER_PT_sidebar"
    bl_space_type = 'VIEW_3D'
    bl_region_type = 'UI'
    bl_category = "WDSRender"

    def draw_header(self, context):
        self.layout.label(text="", **_get_cpu_icon_kwargs())

    def draw(self, context):
        _draw_wdsrender_panel(self.layout, context)


class WDS_PT_RenderPropertiesPanel(bpy.types.Panel):
    bl_label = "WDSRender"
    bl_idname = "WDSRENDER_PT_render_props"
    bl_space_type = 'PROPERTIES'
    bl_region_type = 'WINDOW'
    bl_context = "render"
    bl_options = {'DEFAULT_CLOSED'}

    def draw_header(self, context):
        self.layout.label(text="", **_get_cpu_icon_kwargs())

    def draw(self, context):
        _draw_wdsrender_panel(self.layout, context)


def _restore_cached_folders_timer():
    try:
        ctx = bpy.context
        if ctx and hasattr(ctx, "preferences"):
            prefs = _get_prefs_holder(ctx)
            raw = getattr(prefs, "cached_folders_json", "[]")
            data = json.loads(raw) if raw else []
            _set_cached_folders(data)
    except Exception:
        pass
    return None


classes = (
    WDSRenderPreferences,
    WDS_OT_OpenDashboard,
    WDS_OT_SyncFolders,
    WDS_OT_UseCurrentFrame,
    WDS_OT_SendProject,
    WDS_OT_QuickSendDialog,
    WDS_PT_SidebarPanel,
    WDS_PT_RenderPropertiesPanel,
)


def register():
    global _orig_file_draw, _file_menu_hook_active

    _init_cpu_icon()

    for cls in classes:
        bpy.utils.register_class(cls)

    bpy.types.Scene.server_url = bpy.props.StringProperty(
        name="Server IP",
        default="127.0.0.1:9000",
    )
    bpy.types.Scene.server_pin = bpy.props.StringProperty(
        name="Password",
        default="",
        subtype='PASSWORD',
    )
    bpy.types.Scene.server_pin_visible = bpy.props.StringProperty(
        name="Password",
        get=_get_pin_visible,
        set=_set_pin_visible,
    )
    bpy.types.Scene.show_pin = bpy.props.BoolProperty(
        name="Show Password",
        default=False,
    )
    bpy.types.Scene.cached_folders_json = bpy.props.StringProperty(default="[]")

    bpy.types.Scene.wds_analyze_project = bpy.props.BoolProperty(
        name="Analyze Project",
        description="Analyze the .blend file on the server to populate scene, camera, frames, and engine settings",
        default=False,
    )
    bpy.types.Scene.wds_render_animation = bpy.props.BoolProperty(
        name="Render Animation",
        description="Render the full frame range; disable to render a single frame",
        default=True,
    )
    bpy.types.Scene.wds_frame_mode = bpy.props.EnumProperty(
        name="Frame Selection",
        description="Choose whether to render the current timeline frame or a custom frame number",
        items=(
            ('CURRENT', "Current Frame", "Always render the active timeline frame"),
            ('CUSTOM', "Custom Frame", "Render a specific frame number"),
        ),
        default='CURRENT',
    )
    bpy.types.Scene.wds_single_frame = bpy.props.IntProperty(
        name="Single Frame",
        description="Frame number to render when Custom Frame is selected",
        default=1,
    )
    bpy.types.Scene.wds_timeout_min = bpy.props.IntProperty(
        name="Timeout (Min)",
        description="Minutes per frame before auto-restart on the WDSRender server",
        default=20,
        min=1,
        max=1440,
    )
    bpy.types.Scene.wds_restart_per_frame = bpy.props.BoolProperty(
        name="Restart Blender Per Frame",
        description="Clears VRAM between frames (disables persistent Blender session speed-up)",
        default=False,
    )
    bpy.types.Scene.wds_redirect_fon = bpy.props.BoolProperty(
        name="Redirect FONs",
        description="Redirect Compositor File Output Nodes to the WDSRender server output directory",
        default=True,
    )

    bpy.types.Scene.wds_auto_start = bpy.props.BoolProperty(
        name="Start Rendering Automatically",
        description="Automatically start rendering as soon as the project is uploaded",
        default=True,
    )
    bpy.types.Scene.wds_priority = bpy.props.BoolProperty(
        name="Render as Priority",
        description="Insert the project right above the first currently rendering task in the queue",
        default=False,
    )
    bpy.types.Scene.wds_folder = bpy.props.EnumProperty(
        name="Folder",
        description="Assign this project to a WDSRender folder",
        items=_get_folder_items,
    )

    bpy.types.Scene.wds_collapse_project = bpy.props.BoolProperty(default=False)
    bpy.types.Scene.wds_collapse_queue = bpy.props.BoolProperty(default=False)
    bpy.types.Scene.wds_is_sending = bpy.props.BoolProperty(default=False)
    bpy.types.Scene.wds_status_message = bpy.props.StringProperty(default="")
    bpy.types.Scene.wds_progress = bpy.props.FloatProperty(
        name="Progress",
        default=0.0,
        min=0.0,
        max=100.0,
        subtype='PERCENTAGE',
    )
    bpy.types.Scene.wds_last_result = bpy.props.StringProperty(default="")
    bpy.types.Scene.wds_last_error = bpy.props.BoolProperty(default=False)
    bpy.types.Scene.wds_last_warning = bpy.props.StringProperty(default="")
    bpy.types.Scene.wds_last_warning_details = bpy.props.StringProperty(default="")

    bpy.types.TOPBAR_MT_render.append(_draw_render_menu)

    if hasattr(bpy.types, "TOPBAR_MT_file"):
        if _orig_file_draw is None and bpy.types.TOPBAR_MT_file.draw is not _wrapped_file_draw:
            _orig_file_draw = bpy.types.TOPBAR_MT_file.draw
        bpy.types.TOPBAR_MT_file.draw = _wrapped_file_draw
        _file_menu_hook_active = True

    bpy.app.timers.register(_restore_cached_folders_timer, first_interval=0.1)


def unregister():
    global _orig_file_draw, _file_menu_hook_active

    _file_menu_hook_active = False
    if hasattr(bpy.types, "TOPBAR_MT_file") and _orig_file_draw is not None:
        if bpy.types.TOPBAR_MT_file.draw is _wrapped_file_draw:
            bpy.types.TOPBAR_MT_file.draw = _orig_file_draw
            _orig_file_draw = None

    if hasattr(bpy.types, "TOPBAR_MT_render"):
        try:
            bpy.types.TOPBAR_MT_render.remove(_draw_render_menu)
        except Exception:
            pass

    for prop_name in (
        "server_url", "server_pin", "server_pin_visible", "show_pin", "cached_folders_json",
        "wds_analyze_project", "wds_render_animation", "wds_frame_mode", "wds_single_frame",
        "wds_timeout_min", "wds_restart_per_frame", "wds_redirect_fon",
        "wds_auto_start", "wds_priority", "wds_folder",
        "wds_collapse_project", "wds_collapse_queue", "wds_is_sending",
        "wds_status_message", "wds_progress", "wds_last_result", "wds_last_error",
        "wds_last_warning", "wds_last_warning_details",
    ):
        if hasattr(bpy.types.Scene, prop_name):
            delattr(bpy.types.Scene, prop_name)

    for cls in reversed(classes):
        bpy.utils.unregister_class(cls)

    if _PREVIEWS_AVAILABLE:
        for pcoll in _preview_collections.values():
            try:
                bpy.utils.previews.remove(pcoll)
            except Exception:
                pass
    _preview_collections.clear()


if __name__ == "__main__":
    register()
