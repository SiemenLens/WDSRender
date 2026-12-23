import os
import sys
import json
import time
import glob
import shutil
import zipfile
import socket
import queue
import re
import uuid
import argparse
import threading
import subprocess
import urllib.request
import urllib.error
import math
import ctypes
import platform
import psutil
from flask import Flask, request, jsonify, send_file
from werkzeug.serving import make_server

APP_DIR = os.path.dirname(sys.executable) if getattr(sys, "frozen", False) else os.path.dirname(os.path.abspath(__file__))
DEFAULT_PORT = 9001
NODE_NAME = socket.gethostname()
HELPER_PASSWORD = ""
WORK_DIR = os.path.abspath(os.path.join(APP_DIR, "helper_workfiles"))
BLENDER_SEARCH_DIR = r"C:\Program Files\Blender Foundation" if platform.system() == "Windows" else "/opt"
LAUNCHER_CFG_FILE = os.path.join(APP_DIR, "wdshelper_config.json")

def init_work_dir(target_dir=None):
    global WORK_DIR
    if target_dir:
        WORK_DIR = os.path.abspath(target_dir)
    for sub in ("projects", "frames", "fon", "scripts", "previews"):
        os.makedirs(os.path.join(WORK_DIR, sub), exist_ok=True)
    if "node_state" in globals():
        node_state["preview_path"] = os.path.join(WORK_DIR, "previews", "latest.png")

init_work_dir()

app = Flask(__name__)


def get_installed_blenders(custom_dir=None):
    blenders = {}
    search_dirs = [custom_dir] if (custom_dir and os.path.isdir(custom_dir)) else [
        BLENDER_SEARCH_DIR,
        r"C:\Program Files\Blender Foundation",
        r"D:\Program Files\Blender Foundation",
    ]
    seen = set()
    for sdir in search_dirs:
        if not sdir or sdir in seen or not os.path.isdir(sdir):
            continue
        seen.add(sdir)
        try:
            for folder in os.listdir(sdir):
                for exe_name in ("blender.exe", "blender"):
                    exe_path = os.path.join(sdir, folder, exe_name)
                    if os.path.isfile(exe_path):
                        blenders[folder] = exe_path
                        break
        except OSError:
            pass

    sorted_blenders = dict(sorted(blenders.items(), reverse=True))
    if not sorted_blenders:
        fallback = shutil.which("blender")
        if fallback:
            sorted_blenders["System PATH Default"] = fallback
        else:
            sorted_blenders["Blender (Not Found)"] = "blender"
    return sorted_blenders


def _parse_blender_version(name_str):
    m = re.search(r'(\d+)\.(\d+)(?:\.(\d+))?', str(name_str or ""))
    if not m:
        return None
    return (int(m.group(1)), int(m.group(2)), int(m.group(3) or 0))


def resolve_blender_for_helper(target_name):
    if not target_name or not AVAILABLE_BLENDERS:
        return LATEST_BLENDER_NAME, LATEST_BLENDER_CMD
    if target_name in AVAILABLE_BLENDERS:
        return target_name, AVAILABLE_BLENDERS[target_name]
    tver = _parse_blender_version(target_name)
    if tver:
        parsed = []
        for k, v in AVAILABLE_BLENDERS.items():
            pv = _parse_blender_version(k)
            if pv:
                parsed.append((pv, k, v))
        higher = sorted([x for x in parsed if x[0] >= tver], key=lambda x: x[0])
        if higher:
            return higher[0][1], higher[0][2]
        lower = sorted([x for x in parsed if x[0] < tver], key=lambda x: x[0], reverse=True)
        if lower:
            return lower[0][1], lower[0][2]
    return LATEST_BLENDER_NAME, LATEST_BLENDER_CMD


AVAILABLE_BLENDERS = get_installed_blenders()
LATEST_BLENDER_NAME = list(AVAILABLE_BLENDERS.keys())[0] if AVAILABLE_BLENDERS else "System Default"
LATEST_BLENDER_CMD = list(AVAILABLE_BLENDERS.values())[0] if AVAILABLE_BLENDERS else "blender"


def get_lan_ip():
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        try:
            return socket.gethostbyname(socket.gethostname())
        except Exception:
            return "127.0.0.1"


def _subprocess_no_window_kwargs():
    if platform.system() == "Windows":
        return {"creationflags": 0x08000000}
    return {}


_hw_names_lock = threading.Lock()
_hw_names_cache = {"cpu_name": None, "gpu_name": None}


def _clean_hw_name(raw, fallback):
    s = re.sub(r'\((?:R|TM|r|tm)\)', '', str(raw or ""))
    s = re.sub(r'\s+', ' ', s).strip()
    return s or fallback


def _get_cpu_name():
    with _hw_names_lock:
        if _hw_names_cache["cpu_name"]:
            return _hw_names_cache["cpu_name"]
    name = None
    if platform.system() == "Windows":
        try:
            import winreg
            with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"HARDWARE\DESCRIPTION\System\CentralProcessor\0") as k:
                val, _ = winreg.QueryValueEx(k, "ProcessorNameString")
                if val:
                    name = str(val)
        except Exception:
            pass
    elif platform.system() == "Linux":
        try:
            with open("/proc/cpuinfo", "r", encoding="utf-8", errors="replace") as f:
                for ln in f:
                    if ln.lower().startswith("model name") and ":" in ln:
                        name = ln.split(":", 1)[1].strip()
                        break
        except Exception:
            pass
    elif platform.system() == "Darwin":
        try:
            name = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True, timeout=2).strip()
        except Exception:
            pass
    if not name:
        name = platform.processor() or "CPU"
    cleaned = _clean_hw_name(name, "CPU")
    with _hw_names_lock:
        _hw_names_cache["cpu_name"] = cleaned
    return cleaned


def _get_fallback_gpu_name():
    with _hw_names_lock:
        if _hw_names_cache["gpu_name"]:
            return _hw_names_cache["gpu_name"]
    name = None
    if platform.system() == "Windows":
        try:
            ps_exe = shutil.which("powershell") or r"C:\Windows\System32\WindowsPowerShell\v1.0\powershell.exe"
            raw = subprocess.check_output(
                [ps_exe, "-NoProfile", "-ExecutionPolicy", "Bypass", "-Command",
                 "(Get-CimInstance Win32_VideoController | Where-Object { $_.Name -notmatch 'Basic Display|Remote|Indirect' } | Select-Object -First 1 -ExpandProperty Name)"],
                text=True, stderr=subprocess.DEVNULL, timeout=4.0, **_subprocess_no_window_kwargs(),
            ).strip()
            if raw:
                name = raw.splitlines()[0].strip()
        except Exception:
            pass
    cleaned = _clean_hw_name(name, "GPU")
    with _hw_names_lock:
        _hw_names_cache["gpu_name"] = cleaned
    return cleaned


def collect_sysinfo():
    cpu_load = psutil.cpu_percent(interval=None)
    mem = psutil.virtual_memory()
    disk = psutil.disk_usage(WORK_DIR)

    gpu_load, gpu_temp = 0, 0
    gpu_name = None
    try:
        res = subprocess.check_output(
            ['nvidia-smi', '--query-gpu=utilization.gpu,temperature.gpu,name', '--format=csv,noheader,nounits'],
            text=True,
            stderr=subprocess.DEVNULL,
            timeout=2,
            **_subprocess_no_window_kwargs(),
        )
        best_load = -1
        for line in res.strip().splitlines():
            parts = [p.strip() for p in line.split(',')]
            if len(parts) >= 2:
                u = int(float(parts[0]))
                t = int(float(parts[1]))
                nm = ', '.join(parts[2:]).strip() if len(parts) >= 3 else None
                if u > best_load:
                    best_load = u
                    gpu_load, gpu_temp = max(0, u), max(0, t)
                    if nm:
                        gpu_name = _clean_hw_name(nm, "GPU")
    except Exception:
        pass

    cpu_temp = "N/A"
    try:
        if hasattr(psutil, "sensors_temperatures"):
            temps = psutil.sensors_temperatures()
            if temps:
                for _, entries in temps.items():
                    if entries:
                        cpu_temp = int(entries[0].current)
                        break
    except Exception:
        pass

    return {
        "cpu_name": _get_cpu_name(),
        "cpu_load": cpu_load,
        "cpu_temp": cpu_temp,
        "ram_load": mem.percent,
        "ram_used": round(mem.used / (1024**3), 1),
        "ram_total": round(mem.total / (1024**3), 1),
        "gpu_name": gpu_name or _get_fallback_gpu_name(),
        "gpu_load": gpu_load,
        "gpu_temp": gpu_temp,
        "disk_load": disk.percent,
        "disk_free": round(disk.free / (1024**3), 1),
        "disk_total": round(disk.total / (1024**3), 1),
    }


def make_default_live_stats():
    return {
        "frame": "--",
        "tiles": "-- / --",
        "sample": "-- / --",
        "mem": "--",
        "peak_mem": "--",
        "time": "--:--.--",
        "remaining": "--:--.--",
    }


def parse_blender_line(line, live_stats):
    m_frame = re.search(r'(?:Fra|Frame)[:\s]*(\d+)', line)
    if m_frame:
        live_stats['frame'] = int(m_frame.group(1))

    m_time = re.search(r'Time[:\s]*([\d:\.]+)', line)
    if m_time:
        live_stats['time'] = m_time.group(1)

    m_rem = re.search(r'Remaining:\s*([\d:\.]+)', line)
    if m_rem:
        live_stats['remaining'] = m_rem.group(1)

    m_mem = re.search(r'Mem[:\s]*([\d\.]+M)', line)
    if m_mem:
        live_stats['mem'] = m_mem.group(1)

    m_peak = re.search(r'Peak[:\s]*([\d\.]+M)', line)
    if m_peak:
        live_stats['peak_mem'] = m_peak.group(1)

    m_tiles = re.search(r'(?:Rendered|Tiles?)[\s:]*(\d+)\s*(?:/|of)\s*(\d+)\s*Tiles?', line, re.IGNORECASE)
    if m_tiles:
        live_stats['tiles'] = f"{int(m_tiles.group(1))} / {int(m_tiles.group(2))}"

    m_sample = re.search(r'Sample\s+(\d+)\s*(?:/|of)\s*(\d+)', line, re.IGNORECASE)
    if not m_sample:
        m_sample = re.search(r'(\d+)\s*/\s*(\d+)\s*Samples?', line, re.IGNORECASE)
    if m_sample:
        live_stats['sample'] = f"{int(m_sample.group(1))} / {int(m_sample.group(2))}"


node_lock = threading.RLock()
node_state = {
    "busy": False,
    "current_job_id": None,
    "current_frame": None,
    "stop_after_frame": False,
    "cancelled": False,
    "live_stats": make_default_live_stats(),
    "logs": "",
    "log_total_len": 0,
    "preview_seq": 0,
    "preview_path": os.path.join(WORK_DIR, "previews", "latest.png"),
}

active_oneshot_proc = None
persistent_session = None


def append_log(text):
    with node_lock:
        node_state["logs"] += text
        node_state["log_total_len"] += len(text)
        if len(node_state["logs"]) > 50000:
            node_state["logs"] = node_state["logs"][-50000:]


def close_persistent_session(force=False):
    global persistent_session
    sess = persistent_session
    persistent_session = None
    if not sess:
        return
    if not force:
        try:
            if sess.get("conn"):
                sess["conn"].sendall(b'{"cmd": "quit"}\n')
        except Exception:
            pass
    try:
        if sess.get("conn"):
            sess["conn"].close()
    except Exception:
        pass
    try:
        if sess.get("server_sock"):
            sess["server_sock"].close()
    except Exception:
        pass
    proc = sess.get("proc")
    if proc and proc.poll() is None:
        if force:
            try:
                proc.terminate()
            except Exception:
                pass
        else:
            try:
                proc.wait(timeout=3)
            except Exception:
                try:
                    proc.terminate()
                except Exception:
                    pass


def cleanup_temp_job_outputs(job_id):
    """Remove only temporary frame/FON/script files for a job (keeps cached project)."""
    dirs_to_remove = [
        os.path.join(WORK_DIR, "frames", job_id),
        os.path.join(WORK_DIR, "fon", job_id),
    ]
    for d in dirs_to_remove:
        if os.path.exists(d):
            try:
                shutil.rmtree(d, ignore_errors=True)
            except Exception:
                pass

    for script_file in glob.glob(os.path.join(WORK_DIR, "scripts", f"*{job_id}*.py")):
        try:
            os.remove(script_file)
        except OSError:
            pass


def cleanup_job_files(job_id, remove_project=True):
    with node_lock:
        if node_state.get("busy") and node_state.get("current_job_id") == job_id:
            if not remove_project:
                return

    if persistent_session and persistent_session.get("job_id") == job_id:
        close_persistent_session(force=True)

    dirs_to_remove = [
        os.path.join(WORK_DIR, "frames", job_id),
        os.path.join(WORK_DIR, "fon", job_id),
    ]
    if remove_project:
        dirs_to_remove.append(os.path.join(WORK_DIR, "projects", job_id))

    for d in dirs_to_remove:
        if os.path.exists(d):
            try:
                shutil.rmtree(d, ignore_errors=True)
            except Exception:
                pass

    for script_file in glob.glob(os.path.join(WORK_DIR, "scripts", f"*{job_id}*.py")):
        try:
            os.remove(script_file)
        except OSError:
            pass

    with node_lock:
        if node_state.get("current_job_id") == job_id and not node_state.get("busy"):
            node_state["current_job_id"] = None
            node_state["current_frame"] = None
            node_state["live_stats"] = make_default_live_stats()


def _find_blend_in_dir(proj_dir, blend_relpath):
    if blend_relpath:
        norm_rel = blend_relpath.replace("\\", "/").lstrip("/")
        candidate = os.path.join(proj_dir, norm_rel)
        if os.path.exists(candidate):
            return candidate
        base_candidate = os.path.join(proj_dir, os.path.basename(norm_rel))
        if os.path.exists(base_candidate):
            return base_candidate

    for root, _, files in os.walk(proj_dir):
        for fn in files:
            if fn.lower().endswith(".blend"):
                return os.path.join(root, fn)
    return None


def download_and_extract_project(master_url, job_id, blend_relpath):
    proj_dir = os.path.join(WORK_DIR, "projects", job_id)
    ready_marker = os.path.join(proj_dir, ".package_ready")

    if os.path.exists(ready_marker):
        existing_blend = _find_blend_in_dir(proj_dir, blend_relpath)
        if existing_blend:
            append_log(f"[Helper] Reusing cached project for job {job_id}.\n")
            return existing_blend

    if os.path.exists(proj_dir):
        shutil.rmtree(proj_dir, ignore_errors=True)

    os.makedirs(proj_dir, exist_ok=True)
    zip_path = os.path.join(proj_dir, f"{job_id}_pkg.zip")
    dl_url = f"{master_url}/api/node/download_project/{job_id}"
    append_log(f"[Helper] Downloading project package from {dl_url}...\n")

    req = urllib.request.Request(dl_url, headers={"User-Agent": "WDSRenderHelper/1.0"})
    with urllib.request.urlopen(req, timeout=300) as resp, open(zip_path, "wb") as out_f:
        while True:
            if node_state.get("cancelled"):
                raise RuntimeError("Download cancelled by master")
            chunk = resp.read(1024 * 1024)
            if not chunk:
                break
            out_f.write(chunk)

    if node_state.get("cancelled"):
        raise RuntimeError("Download cancelled by master")

    append_log("[Helper] Extracting project package...\n")
    with zipfile.ZipFile(zip_path, "r") as zf:
        zf.extractall(proj_dir)

    try:
        os.remove(zip_path)
    except OSError:
        pass

    blend_path = _find_blend_in_dir(proj_dir, blend_relpath)
    if not blend_path:
        raise FileNotFoundError("No .blend file found inside downloaded project package")

    with open(ready_marker, "w", encoding="utf-8") as mf:
        mf.write(str(time.time()))

    return blend_path


def post_json_master(url, payload):
    data = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=data,
        headers={"Content-Type": "application/json", "User-Agent": "WDSRenderHelper/1.0"},
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        return resp.read()


def upload_frame_to_master(master_url, job_id, node_id, frame, render_time_sec, image_path, fon_dir):
    fon_zip_path = None
    if os.path.exists(fon_dir):
        fon_files = []
        for root, _, files in os.walk(fon_dir):
            for fn in files:
                fon_files.append(os.path.join(root, fn))
        if fon_files:
            fon_zip_path = os.path.join(WORK_DIR, "frames", f"{job_id}_{frame}_fon.zip")
            with zipfile.ZipFile(fon_zip_path, "w", zipfile.ZIP_DEFLATED) as zf:
                for fp in fon_files:
                    zf.write(fp, os.path.relpath(fp, fon_dir))

    boundary = f"----WDSHelperUpload{uuid.uuid4().hex}"
    body = bytearray()

    fields = {
        "job_id": str(job_id),
        "node_id": str(node_id),
        "frame": str(frame),
        "render_time": f"{render_time_sec:.3f}",
    }
    for k, v in fields.items():
        body.extend(f"--{boundary}\r\n".encode("utf-8"))
        body.extend(f'Content-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode("utf-8"))

    if image_path and os.path.exists(image_path):
        fname = os.path.basename(image_path)
        body.extend(f"--{boundary}\r\n".encode("utf-8"))
        body.extend(f'Content-Disposition: form-data; name="image"; filename="{fname}"\r\n'.encode("utf-8"))
        body.extend(b"Content-Type: image/png\r\n\r\n")
        with open(image_path, "rb") as f:
            body.extend(f.read())
        body.extend(b"\r\n")

    if fon_zip_path and os.path.exists(fon_zip_path):
        fname = os.path.basename(fon_zip_path)
        body.extend(f"--{boundary}\r\n".encode("utf-8"))
        body.extend(f'Content-Disposition: form-data; name="fon_zip"; filename="{fname}"\r\n'.encode("utf-8"))
        body.extend(b"Content-Type: application/zip\r\n\r\n")
        with open(fon_zip_path, "rb") as f:
            body.extend(f.read())
        body.extend(b"\r\n")

    body.extend(f"--{boundary}--\r\n".encode("utf-8"))

    req = urllib.request.Request(f"{master_url}/api/node/submit_frame", data=bytes(body), method="POST")
    req.add_header("Content-Type", f"multipart/form-data; boundary={boundary}")
    req.add_header("User-Agent", "WDSRenderHelper/1.0")
    with urllib.request.urlopen(req, timeout=180) as resp:
        resp.read()

    if image_path and os.path.exists(image_path):
        try:
            os.remove(image_path)
        except OSError:
            pass
    if fon_zip_path and os.path.exists(fon_zip_path):
        try:
            os.remove(fon_zip_path)
        except OSError:
            pass
    if os.path.exists(fon_dir):
        for root, dirs, files in os.walk(fon_dir, topdown=False):
            for fn in files:
                try:
                    os.remove(os.path.join(root, fn))
                except OSError:
                    pass
            for dr in dirs:
                try:
                    os.rmdir(os.path.join(root, dr))
                except OSError:
                    pass


def build_overrides_code(settings, fon_dir):
    scene_val = json.dumps(str(settings.get("scene", "Default")))
    camera_val = json.dumps(str(settings.get("camera", "Default")))
    renderer_val = json.dumps(str(settings.get("renderer", "Default")))
    res_x_val = json.dumps(str(settings.get("res_x", "Default")))
    res_y_val = json.dumps(str(settings.get("res_y", "Default")))
    device_val = json.dumps(str(settings.get("device", "GPU")))
    gpu_engine_val = json.dumps(str(settings.get("gpu_engine", "OPTIX")).upper())
    samples_val = json.dumps(str(settings.get("samples", "Default")))
    redirect_fon = bool(settings.get("redirect_fon", True))
    fon_dir_val = json.dumps(fon_dir)

    code = f"""import bpy, os, glob, shutil, time, json, sys, socket

target_scene = {scene_val}
if target_scene != 'Default' and target_scene in bpy.data.scenes:
    scene = bpy.data.scenes[target_scene]
else:
    scene = bpy.context.scene

target_camera = {camera_val}
if target_camera and target_camera != 'Default':
    cam_obj = scene.objects.get(target_camera) or bpy.data.objects.get(target_camera)
    if cam_obj and cam_obj.type == 'CAMERA':
        scene.camera = cam_obj
    else:
        print("--- CAMERA OVERRIDE WARN: Camera '" + str(target_camera) + "' not found ---", flush=True)

target_renderer = {renderer_val}
if target_renderer != 'Default':
    scene.render.engine = target_renderer

res_x = {res_x_val}
res_y = {res_y_val}
if res_x != 'Default' and res_x.isdigit():
    scene.render.resolution_x = int(res_x)
if res_y != 'Default' and res_y.isdigit():
    scene.render.resolution_y = int(res_y)

device_setting = {device_val}
gpu_engine_setting = {gpu_engine_val}
if scene.render.engine == 'CYCLES' and hasattr(scene, 'cycles'):
    scene.cycles.device = device_setting
    if device_setting == 'GPU':
        prefs = bpy.context.preferences
        if 'cycles' in prefs.addons:
            cprefs = prefs.addons['cycles'].preferences
            engine_order = ('CUDA', 'OPTIX', 'HIP', 'METAL', 'ONEAPI') if gpu_engine_setting == 'CUDA' else ('OPTIX', 'CUDA', 'HIP', 'METAL', 'ONEAPI')
            for compute_type in engine_order:
                try:
                    cprefs.compute_device_type = compute_type
                    cprefs.get_devices()
                    valid_devices = [d for d in cprefs.devices if d.type == compute_type]
                    if valid_devices:
                        for d in cprefs.devices:
                            d.use = (d.type == compute_type)
                        break
                except Exception:
                    pass

samples_val = {samples_val}
if samples_val != 'Default' and samples_val.isdigit():
    if scene.render.engine == 'CYCLES':
        scene.cycles.samples = int(samples_val)
    elif hasattr(scene, 'eevee') and hasattr(scene.eevee, 'taa_render_samples'):
        scene.eevee.taa_render_samples = int(samples_val)

if hasattr(scene.render.image_settings, 'media_type'):
    scene.render.image_settings.media_type = 'IMAGE'

scene.render.image_settings.file_format = 'PNG'
scene.render.image_settings.color_mode = 'RGBA'
scene.render.use_file_extension = True
"""
    if redirect_fon:
        code += f"""
print("--- FON REDIRECT INIT ---", flush=True)
try:
    fon_dir = {fon_dir_val}
    if not fon_dir.endswith('/') and not fon_dir.endswith(chr(92)):
        fon_dir += '/'

    nodes_changed = 0
    trees = list(bpy.data.node_groups)
    for s_obj in bpy.data.scenes:
        if getattr(s_obj, 'use_nodes', False):
            tree = getattr(s_obj, 'node_tree', None)
            if not tree:
                tree = getattr(s_obj, 'compositing_node_group', None)
            if tree:
                trees.append(tree)

    for tree in trees:
        for node in tree.nodes:
            if node.bl_idname == 'CompositorNodeOutputFile' or getattr(node, 'type', '') == 'OUTPUT_FILE':
                try:
                    if hasattr(node, 'directory'):
                        node.directory = fon_dir
                    elif hasattr(node, 'base_path'):
                        node.base_path = fon_dir

                    if hasattr(node, 'file_name'):
                        p = node.file_name
                        if p:
                            p = p.replace(chr(92), '/')
                            if ':' in p: p = p.split(':')[-1]
                            while p.startswith('/'): p = p[1:]
                            node.file_name = p

                    slots = getattr(node, 'file_output_items', getattr(node, 'file_slots', []))
                    for slot in slots:
                        if hasattr(slot, 'path'):
                            p = slot.path
                            if p:
                                p = p.replace(chr(92), '/')
                                if ':' in p: p = p.split(':')[-1]
                                while p.startswith('/'): p = p[1:]
                                slot.path = p
                        elif hasattr(slot, 'name'):
                            p = slot.name
                            if p:
                                p = p.replace(chr(92), '/')
                                if ':' in p: p = p.split(':')[-1]
                                while p.startswith('/'): p = p[1:]
                                slot.name = p

                    nodes_changed += 1
                except Exception as ne:
                    print("--- FON NODE ERR: " + str(ne), flush=True)

    print("--- FON REDIRECT OK: Changed " + str(nodes_changed) + " Nodes ---", flush=True)
except Exception as e:
    print("--- FON REDIRECT FATAL ERR: " + str(e), flush=True)
"""
    return code


def write_oneshot_script(job_id, settings, frame_dir, fon_dir, preview_path):
    script_path = os.path.join(WORK_DIR, "scripts", f"oneshot_{job_id}.py")
    base_code = build_overrides_code(settings, fon_dir)
    out_prefix = os.path.join(frame_dir, f"{job_id}_")

    extra = f"""
scene.render.filepath = {json.dumps(out_prefix)}

def copy_preview(sc, depsgraph):
    pattern = os.path.join({json.dumps(frame_dir)}, f"{job_id}_[0-9]*.png")
    files = glob.glob(pattern)
    if files:
        latest_file = max(files, key=os.path.getmtime)
        for _ in range(4):
            try:
                shutil.copy2(latest_file, {json.dumps(preview_path)})
                print("---PREVIEW_SAVED---", flush=True)
                break
            except Exception:
                time.sleep(0.15)

bpy.app.handlers.render_post.append(copy_preview)
"""
    _inner = base_code + extra
    _wrapped = (
        "import sys, traceback\n"
        "try:\n"
        + "\n".join("    " + _ln for _ln in _inner.splitlines())
        + "\nexcept Exception:\n"
        "    print('---SCRIPT_ERROR---', flush=True)\n"
        "    print(traceback.format_exc(), flush=True)\n"
        "    sys.exit(1)\n"
    )
    with open(script_path, "w", encoding="utf-8") as f:
        f.write(_wrapped)
    return script_path


def write_persistent_script(job_id, settings, frame_dir, fon_dir, preview_path):
    script_path = os.path.join(WORK_DIR, "scripts", f"persist_{job_id}.py")
    base_code = build_overrides_code(settings, fon_dir)
    out_prefix = os.path.join(frame_dir, f"{job_id}_")

    loop_code = f"""
argv = sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else []
ipc_port = int(argv[0])

sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
sock.connect(("127.0.0.1", ipc_port))
sock_file = sock.makefile("r", encoding="utf-8")

def send_msg(obj):
    sock.sendall((json.dumps(obj) + "\\n").encode("utf-8"))

send_msg({{"event": "ready"}})

while True:
    line = sock_file.readline()
    if not line:
        break
    try:
        cmd = json.loads(line.strip())
    except Exception:
        continue

    if cmd.get("cmd") == "quit":
        break

    if cmd.get("cmd") == "render":
        frame = int(cmd["frame"])
        is_anim = bool(cmd.get("is_animation", True))
        try:
            scene.frame_set(frame)
            if is_anim:
                scene.frame_start = frame
                scene.frame_end = frame
                scene.render.filepath = {json.dumps(out_prefix)}
                bpy.ops.render.render(animation=True)
                expected = os.path.join({json.dumps(frame_dir)}, f"{job_id}_{{frame:04d}}.png")
                if not os.path.exists(expected):
                    matches = glob.glob(os.path.join({json.dumps(frame_dir)}, f"{job_id}_*{{frame}}.png"))
                    expected = matches[0] if matches else expected
            else:
                expected = os.path.join({json.dumps(frame_dir)}, f"{job_id}_{{frame:04d}}.png")
                scene.render.filepath = os.path.join({json.dumps(frame_dir)}, f"{job_id}_{{frame:04d}}")
                bpy.ops.render.render(write_still=True)

            if os.path.exists(expected):
                for _ in range(4):
                    try:
                        shutil.copy2(expected, {json.dumps(preview_path)})
                        print("---PREVIEW_SAVED---", flush=True)
                        break
                    except Exception:
                        time.sleep(0.15)

            send_msg({{"event": "frame_done", "frame": frame, "ok": True, "file": expected}})
        except Exception as exc:
            send_msg({{"event": "frame_done", "frame": frame, "ok": False, "error": str(exc)}})

try:
    sock.close()
except Exception:
    pass
"""
    _inner = base_code + loop_code
    _wrapped = (
        "import sys, traceback\n"
        "try:\n"
        + "\n".join("    " + _ln for _ln in _inner.splitlines())
        + "\nexcept Exception:\n"
        "    print('---SCRIPT_ERROR---', flush=True)\n"
        "    print(traceback.format_exc(), flush=True)\n"
        "    sys.exit(1)\n"
    )
    with open(script_path, "w", encoding="utf-8") as f:
        f.write(_wrapped)
    return script_path


def execute_assigned_frame(task):
    global active_oneshot_proc, persistent_session

    master_url = task["master_url"]
    node_id = task["node_id"]
    job_id = task["job_id"]
    frame = int(task["frame"])
    blend_relpath = task["blend_relpath"]
    settings = task["settings"]

    frame_dir = os.path.join(WORK_DIR, "frames", job_id)
    fon_dir = os.path.join(WORK_DIR, "fon", job_id)
    os.makedirs(frame_dir, exist_ok=True)
    if settings.get("redirect_fon", True):
        os.makedirs(fon_dir, exist_ok=True)

    preview_path = node_state["preview_path"]
    is_anim = bool(settings.get("is_animation", True))
    is_rpf = bool(settings.get("restart_per_frame", False))
    use_persistent = is_anim and not is_rpf
    timeout_min = float(settings.get("timeout_min", 20))

    chosen_bname, blender_cmd = resolve_blender_for_helper(settings.get("blender_name"))
    settings_sig = json.dumps({
        "blender_cmd": blender_cmd,
        "scene": settings.get("scene"),
        "renderer": settings.get("renderer"),
        "res_x": settings.get("res_x"),
        "res_y": settings.get("res_y"),
        "device": settings.get("device"),
        "gpu_engine": settings.get("gpu_engine", "OPTIX"),
        "samples": settings.get("samples"),
        "redirect_fon": settings.get("redirect_fon"),
    }, sort_keys=True)

    append_log(f"\n[Helper] Assigned Job {job_id} Frame {frame} (Blender: {chosen_bname})\n")

    try:
        blend_path = download_and_extract_project(master_url, job_id, blend_relpath)
    except Exception as exc:
        if node_state.get("cancelled"):
            proj_dir = os.path.join(WORK_DIR, "projects", job_id)
            if not os.path.exists(os.path.join(proj_dir, ".package_ready")) and os.path.exists(proj_dir):
                shutil.rmtree(proj_dir, ignore_errors=True)
        else:
            append_log(f"[Helper] Project sync failed: {exc}\n")
            try:
                post_json_master(f"{master_url}/api/node/frame_failed", {
                    "job_id": job_id, "node_id": node_id, "frame": frame,
                    "reason": f"Download error: {exc}", "crashed": True
                })
            except Exception:
                pass
        with node_lock:
            node_state["busy"] = False
            node_state["current_frame"] = None
            node_state["stop_after_frame"] = False
            node_state["cancelled"] = False
        return

    if node_state.get("cancelled"):
        cleanup_temp_job_outputs(job_id)
        with node_lock:
            node_state["busy"] = False
            node_state["current_frame"] = None
            node_state["stop_after_frame"] = False
            node_state["cancelled"] = False
        return

    start_ts = time.time()
    timed_out = False
    oneshot_proc = None

    try:
        if use_persistent:
            sess = persistent_session
            need_new = (
                not sess
                or sess.get("job_id") != job_id
                or sess.get("settings_sig") != settings_sig
                or not sess.get("proc")
                or sess["proc"].poll() is not None
            )

            if need_new:
                close_persistent_session(force=True)
                append_log(f"[Helper] Starting persistent Blender session for job {job_id}...\n")
                script_path = write_persistent_script(job_id, settings, frame_dir, fon_dir, preview_path)

                srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                srv.bind(("127.0.0.1", 0))
                srv.listen(1)
                srv.settimeout(1.0)
                ipc_port = srv.getsockname()[1]

                cmd = [blender_cmd, "-b", blend_path, "--log", "render", "--python-exit-code", "1", "-P", script_path, "--", str(ipc_port)]
                proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace", bufsize=1, **_subprocess_no_window_kwargs())

                log_q = queue.Queue()
                def _reader(p, q_out):
                    try:
                        for ln in iter(p.stdout.readline, ''):
                            q_out.put(ln)
                    except Exception:
                        pass
                    finally:
                        try:
                            p.stdout.close()
                        except Exception:
                            pass

                t_read = threading.Thread(target=_reader, args=(proc, log_q), daemon=True)
                t_read.start()

                conn = None
                accept_deadline = time.time() + 300.0
                while time.time() < accept_deadline:
                    while not log_q.empty():
                        append_log(log_q.get_nowait())
                    if node_state.get("cancelled"):
                        try:
                            proc.terminate()
                        except Exception:
                            pass
                        try:
                            srv.close()
                        except Exception:
                            pass
                        raise RuntimeError("Cancelled by master")
                    if proc.poll() is not None:
                        t_read.join(timeout=1.5)
                        while not log_q.empty():
                            append_log(log_q.get_nowait())
                        try:
                            srv.close()
                        except Exception:
                            pass
                        raise RuntimeError(f"Blender exited during startup (Code {proc.returncode})")
                    try:
                        conn, _ = srv.accept()
                        conn.settimeout(1.0)
                        break
                    except socket.timeout:
                        continue

                if conn is None:
                    try:
                        proc.terminate()
                    except Exception:
                        pass
                    try:
                        srv.close()
                    except Exception:
                        pass
                    raise RuntimeError("IPC accept failed: Blender took >300s to load scene")

                ready = False
                deadline = time.time() + 120.0
                buf = ""
                while time.time() < deadline:
                    while not log_q.empty():
                        append_log(log_q.get_nowait())
                    if node_state.get("cancelled"):
                        try:
                            proc.terminate()
                        except Exception:
                            pass
                        try:
                            conn.close()
                            srv.close()
                        except Exception:
                            pass
                        raise RuntimeError("Cancelled by master")
                    if proc.poll() is not None:
                        t_read.join(timeout=1.5)
                        while not log_q.empty():
                            append_log(log_q.get_nowait())
                        try:
                            conn.close()
                            srv.close()
                        except Exception:
                            pass
                        raise RuntimeError(f"Blender exited during startup (Code {proc.returncode})")
                    try:
                        chunk = conn.recv(4096)
                        if not chunk:
                            try:
                                conn.close()
                                srv.close()
                            except Exception:
                                pass
                            raise RuntimeError("IPC closed during startup")
                        buf += chunk.decode("utf-8", errors="replace")
                        if "\n" in buf:
                            msg_line, buf = buf.split("\n", 1)
                            evt = json.loads(msg_line)
                            if evt.get("event") == "ready":
                                ready = True
                                break
                    except socket.timeout:
                        continue

                if not ready:
                    try:
                        proc.terminate()
                    except Exception:
                        pass
                    try:
                        conn.close()
                        srv.close()
                    except Exception:
                        pass
                    raise RuntimeError("Blender startup timed out waiting for ready signal")

                persistent_session = {
                    "job_id": job_id,
                    "settings_sig": settings_sig,
                    "proc": proc,
                    "server_sock": srv,
                    "conn": conn,
                    "log_q": log_q,
                    "ipc_buf": buf,
                }
                sess = persistent_session

            sess["conn"].sendall((json.dumps({"cmd": "render", "frame": frame, "is_animation": True}) + "\n").encode("utf-8"))
            frame_ok = False
            frame_err = None
            frame_done_evt = False
            rendered_file = None
            start_ts = time.time()

            while not frame_done_evt:
                while not sess["log_q"].empty():
                    ln = sess["log_q"].get_nowait()
                    if "---PREVIEW_SAVED---" in ln:
                        with node_lock:
                            node_state["preview_seq"] += 1
                    else:
                        append_log(ln)
                        with node_lock:
                            parse_blender_line(ln, node_state["live_stats"])

                if node_state.get("cancelled"):
                    close_persistent_session(force=True)
                    break

                if timeout_min > 0 and (time.time() - start_ts) > (timeout_min * 60):
                    timed_out = True
                    append_log(f"\n[!] Frame {frame} timeout ({timeout_min} min) exceeded. Terminating Blender...\n")
                    close_persistent_session(force=True)
                    break

                if sess["proc"].poll() is not None:
                    frame_err = f"Blender crashed with code {sess['proc'].returncode}"
                    close_persistent_session()
                    break

                try:
                    chunk = sess["conn"].recv(4096)
                    if not chunk:
                        frame_err = "IPC closed unexpectedly"
                        close_persistent_session()
                        break
                    sess["ipc_buf"] += chunk.decode("utf-8", errors="replace")
                    while "\n" in sess["ipc_buf"]:
                        msg_line, sess["ipc_buf"] = sess["ipc_buf"].split("\n", 1)
                        if not msg_line.strip():
                            continue
                        evt = json.loads(msg_line)
                        if evt.get("event") == "frame_done":
                            frame_done_evt = True
                            frame_ok = bool(evt.get("ok"))
                            frame_err = evt.get("error")
                            rendered_file = evt.get("file")
                            break
                except socket.timeout:
                    continue

            if sess and sess.get("log_q"):
                while not sess["log_q"].empty():
                    ln = sess["log_q"].get_nowait()
                    if "---PREVIEW_SAVED---" not in ln:
                        append_log(ln)
                        with node_lock:
                            parse_blender_line(ln, node_state["live_stats"])

            if node_state.get("cancelled"):
                cleanup_temp_job_outputs(job_id)
                return

            if frame_ok:
                elapsed = time.time() - start_ts
                if not rendered_file or not os.path.exists(rendered_file):
                    candidates = sorted(glob.glob(os.path.join(frame_dir, f"{job_id}_*.png")), key=os.path.getmtime)
                    rendered_file = candidates[-1] if candidates else None
                upload_frame_to_master(master_url, job_id, node_id, frame, elapsed, rendered_file, fon_dir)
                append_log(f"[Helper] Frame {frame} uploaded to master ({elapsed:.2f}s)\n")
            else:
                raise RuntimeError(frame_err or ("Frame timeout" if timed_out else "Render failed"))

            if node_state.get("stop_after_frame"):
                append_log("[Helper] Node disabled/paused after frame; closing Blender session.\n")
                close_persistent_session()

        else:
            close_persistent_session(force=True)
            script_path = write_oneshot_script(job_id, settings, frame_dir, fon_dir, preview_path)
            cmd = [blender_cmd, "-b", blend_path, "--log", "render", "--python-exit-code", "1", "-P", script_path]
            if is_anim or str(settings.get("start_frame")) != "Default":
                cmd.extend(["-f", str(frame)])
            else:
                cmd.extend(["--python-expr", "import bpy; bpy.ops.render.render(write_still=True)"])

            oneshot_proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace", **_subprocess_no_window_kwargs())
            active_oneshot_proc = oneshot_proc

            q = queue.Queue()
            def _enqueue(out, q_out):
                try:
                    for ln in iter(out.readline, ''):
                        q_out.put(ln)
                except Exception:
                    pass
                finally:
                    try:
                        out.close()
                    except Exception:
                        pass

            threading.Thread(target=_enqueue, args=(oneshot_proc.stdout, q), daemon=True).start()

            while True:
                try:
                    ln = q.get(timeout=1.0)
                except queue.Empty:
                    if oneshot_proc.poll() is not None:
                        break
                    if node_state.get("cancelled"):
                        try:
                            oneshot_proc.terminate()
                        except Exception:
                            pass
                        break
                    if timeout_min > 0 and (time.time() - start_ts) > (timeout_min * 60):
                        timed_out = True
                        append_log(f"\n[!] Frame timeout ({timeout_min} min) exceeded. Terminating Blender...\n")
                        try:
                            oneshot_proc.terminate()
                        except Exception:
                            pass
                        break
                    continue

                if "---PREVIEW_SAVED---" in ln:
                    with node_lock:
                        node_state["preview_seq"] += 1
                else:
                    append_log(ln)
                    with node_lock:
                        parse_blender_line(ln, node_state["live_stats"])

            oneshot_proc.wait()

            if node_state.get("cancelled"):
                cleanup_temp_job_outputs(job_id)
                return

            if oneshot_proc.returncode == 0:
                elapsed = time.time() - start_ts
                expected = os.path.join(frame_dir, f"{job_id}_{frame:04d}.png")
                if not os.path.exists(expected):
                    candidates = sorted(glob.glob(os.path.join(frame_dir, f"{job_id}_*.png")), key=os.path.getmtime)
                    expected = candidates[-1] if candidates else None
                upload_frame_to_master(master_url, job_id, node_id, frame, elapsed, expected, fon_dir)
                append_log(f"[Helper] Frame {frame} uploaded to master ({elapsed:.2f}s)\n")
            else:
                raise RuntimeError(f"Blender exited with code {oneshot_proc.returncode}" + (" (timeout)" if timed_out else ""))

    except Exception as exc:
        close_persistent_session(force=True)
        if node_state.get("cancelled"):
            cleanup_temp_job_outputs(job_id)
        else:
            append_log(f"[Helper] Error rendering frame {frame}: {exc}\n")
            try:
                post_json_master(f"{master_url}/api/node/frame_failed", {
                    "job_id": job_id, "node_id": node_id, "frame": frame,
                    "reason": str(exc), "crashed": True
                })
            except Exception:
                pass
    finally:
        if active_oneshot_proc is oneshot_proc:
            active_oneshot_proc = None
        with node_lock:
            node_state["busy"] = False
            node_state["current_frame"] = None
            node_state["stop_after_frame"] = False
            node_state["cancelled"] = False


@app.before_request
def _check_helper_password():
    if HELPER_PASSWORD and request.path.startswith('/api/node/'):
        if request.headers.get('X-WDS-Password', '') != HELPER_PASSWORD:
            return jsonify({"error": "Invalid Helper Password"}), 401


@app.route('/api/node/info', methods=['GET'])
def api_node_info():
    log_offset = int(request.args.get('log_offset', 0) or 0)
    with node_lock:
        total_len = node_state["log_total_len"]
        logs_buf = node_state["logs"]
        buf_start = total_len - len(logs_buf)

        if log_offset <= buf_start:
            chunk = logs_buf
        elif log_offset >= total_len:
            chunk = ""
        else:
            chunk = logs_buf[log_offset - buf_start:]

        return jsonify({
            "node_name": NODE_NAME,
            "online": True,
            "busy": node_state["busy"],
            "current_job_id": node_state["current_job_id"],
            "current_frame": node_state["current_frame"],
            "sysinfo": collect_sysinfo(),
            "blenders": AVAILABLE_BLENDERS,
            "live_stats": dict(node_state["live_stats"]),
            "log_chunk": chunk,
            "log_next_offset": total_len,
            "preview_seq": node_state["preview_seq"],
        })


@app.route('/api/node/preview', methods=['GET'])
def api_node_preview():
    p = node_state["preview_path"]
    if os.path.exists(p):
        return send_file(p, mimetype='image/png')
    return "", 404


@app.route('/api/node/assign', methods=['POST'])
def api_node_assign():
    data = request.json or {}
    remote_ip = request.remote_addr or "127.0.0.1"
    if remote_ip.startswith("::ffff:"):
        remote_ip = remote_ip[7:]
    master_port = int(data.get("master_port", 9000))
    master_url = f"http://{remote_ip}:{master_port}"

    with node_lock:
        if node_state["busy"]:
            return jsonify({"accepted": False, "reason": "Helper is currently busy"}), 409

        job_id = data["job_id"]
        frame = int(data["frame"])
        is_new_job = (node_state["current_job_id"] != job_id)
        node_state["busy"] = True
        node_state["current_job_id"] = job_id
        node_state["current_frame"] = frame
        node_state["stop_after_frame"] = False
        node_state["cancelled"] = False
        prev_time = "--:--.--" if is_new_job else node_state["live_stats"].get("time", "--:--.--")
        node_state["live_stats"] = make_default_live_stats()
        node_state["live_stats"]["frame"] = frame
        node_state["live_stats"]["time"] = prev_time
        if is_new_job:
            node_state["logs"] = ""
            node_state["log_total_len"] = 0

    task = {
        "master_url": master_url,
        "node_id": data["node_id"],
        "job_id": job_id,
        "frame": frame,
        "blend_relpath": data.get("blend_relpath", "scene.blend"),
        "settings": data.get("settings", {}),
    }
    threading.Thread(target=execute_assigned_frame, args=(task,), daemon=True).start()
    return jsonify({"accepted": True})


@app.route('/api/node/stop_after_frame', methods=['POST'])
def api_node_stop_after_frame():
    with node_lock:
        node_state["stop_after_frame"] = True
    if not node_state.get("busy"):
        close_persistent_session()
    return jsonify({"success": True})


@app.route('/api/node/cancel', methods=['POST'])
def api_node_cancel():
    global active_oneshot_proc
    data = request.json or {}
    job_id = data.get("job_id")
    cleanup_proj = bool(data.get("cleanup", False))
    with node_lock:
        node_state["cancelled"] = True
        node_state["stop_after_frame"] = True
    if active_oneshot_proc and active_oneshot_proc.poll() is None:
        try:
            active_oneshot_proc.terminate()
        except Exception:
            pass
    close_persistent_session(force=True)
    if cleanup_proj and job_id:
        threading.Thread(target=cleanup_job_files, args=(job_id,), kwargs={"remove_project": True}, daemon=True).start()
    return jsonify({"success": True})


@app.route('/api/node/cleanup', methods=['POST'])
def api_node_cleanup():
    data = request.json or {}
    job_id = data.get("job_id")
    if job_id:
        threading.Thread(target=cleanup_job_files, args=(job_id,), kwargs={"remove_project": True}, daemon=True).start()
    return jsonify({"success": True})


_helper_srv = None
_helper_thread = None

def start_wds_helper(node_name, port, password, work_dir, blender_dir):
    global NODE_NAME, HELPER_PASSWORD, BLENDER_SEARCH_DIR
    global AVAILABLE_BLENDERS, LATEST_BLENDER_NAME, LATEST_BLENDER_CMD, _helper_srv, _helper_thread
    if _helper_srv is not None:
        return
    NODE_NAME = node_name.strip() or socket.gethostname()
    HELPER_PASSWORD = str(password or "")
    BLENDER_SEARCH_DIR = blender_dir
    init_work_dir(work_dir)

    AVAILABLE_BLENDERS = get_installed_blenders(BLENDER_SEARCH_DIR)
    LATEST_BLENDER_NAME = list(AVAILABLE_BLENDERS.keys())[0] if AVAILABLE_BLENDERS else "System Default"
    LATEST_BLENDER_CMD = list(AVAILABLE_BLENDERS.values())[0] if AVAILABLE_BLENDERS else "blender"

    psutil.cpu_percent()
    _helper_srv = make_server("0.0.0.0", int(port), app, threaded=True)
    _helper_thread = threading.Thread(target=_helper_srv.serve_forever, daemon=True)
    _helper_thread.start()
    print(f"[WDSHelper] '{NODE_NAME}' listening on {get_lan_ip()}:{port} (Blenders: {len(AVAILABLE_BLENDERS)})")


def stop_wds_helper():
    global _helper_srv, _helper_thread
    if _helper_srv is not None:
        try:
            _helper_srv.shutdown()
            _helper_srv.server_close()
        except Exception:
            pass
        _helper_srv = None
        _helper_thread = None
        print("[WDSHelper] Stopped.")


def run_helper_gui():
    import tkinter as tk
    from tkinter import filedialog, font as tkfont

    BG_MAIN, BG_HEADER, BG_CARD, BG_INPUT = "#111113", "#131316", "#1c1c1f", "#131316"
    BG_CONSOLE, BG_BAR, BORDER_SUBTLE = "#0e0e11", "#18181b", "#27272a"
    TEXT_PRIMARY, TEXT_BODY, TEXT_MUTED, TEXT_DIM = "#f4f4f5", "#e4e4e7", "#a1a1aa", "#71717a"
    ACCENT_BASE, ACCENT_HOVER, ACCENT_LIGHT, ACCENT_LIGHTER, ACCENT_SOFT = "#3b82f6", "#2563eb", "#60a5fa", "#93c5fd", "#172554"
    ACCENT_CYAN, EMERALD_TEXT, AMBER_TEXT, ROSE, ROSE_HOVER = "#22d3ee", "#34d399", "#fbbf24", "#e11d48", "#be123c"

    if platform.system() == "Windows":
        try:
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("wds.render.helper")
        except Exception:
            pass

    def hex_rgb(h): return (int(h[1:3], 16), int(h[3:5], 16), int(h[5:7], 16))
    def rgb_lerp(c1, c2, t):
        t = max(0.0, min(1.0, t))
        return (c1[0] + (c2[0] - c1[0]) * t, c1[1] + (c2[1] - c1[1]) * t, c1[2] + (c2[2] - c1[2]) * t)
    def sd_rbox(px, py, cx, cy, hw, hh, r):
        qx, qy = abs(px - cx) - (hw - r), abs(py - cy) - (hh - r)
        return math.hypot(max(qx, 0.0), max(qy, 0.0)) + min(max(qx, qy), 0.0) - r
    def sd_seg(px, py, ax, ay, bx, by):
        pax, pay, bax, bay = px - ax, py - ay, bx - ax, by - ay
        d = bax * bax + bay * bay
        h = min(1.0, max(0.0, (pax * bax + pay * bay) / d)) if d > 0.0 else 0.0
        return math.hypot(pax - bax * h, pay - bay * h)

    class _Pipe:
        def __init__(self, q_out, orig): self.q_out, self.orig = q_out, orig
        def write(self, txt):
            if txt: self.q_out.put(txt)
            if self.orig:
                try: self.orig.write(txt)
                except Exception: pass
        def flush(self):
            if self.orig:
                try: self.orig.flush()
                except Exception: pass

    class WDSHelperGUI(tk.Tk):
        def __init__(self):
            super().__init__()
            self.title("WDSHelper")
            self.configure(bg=BG_MAIN)
            fams = set(tkfont.families())
            self.ui_font = next((f for f in ("Plus Jakarta Sans", "Segoe UI", "Inter", "Ubuntu") if f in fams), "Arial")
            self.mono_font = next((f for f in ("JetBrains Mono", "Cascadia Mono", "Consolas", "DejaVu Sans Mono") if f in fams), "Courier")

            self.helper_running = False
            self.show_pw = False
            self.lan_ip = get_lan_ip()
            self._log_q = queue.Queue()

            self._icon_64 = self._render_logo(64, True)
            self._icon_32 = self._render_logo(32, True)
            self.iconphoto(True, self._icon_64, self._icon_32)

            cfg = self._load_cfg()
            self.var_name = tk.StringVar(value=cfg.get("node_name", socket.gethostname()))
            self.var_port = tk.StringVar(value=str(cfg.get("port", DEFAULT_PORT)))
            self.var_pw = tk.StringVar(value=cfg.get("password", "1234"))
            self.var_workdir = tk.StringVar(value=cfg.get("work_dir", WORK_DIR))
            self.var_bdir = tk.StringVar(value=cfg.get("blender_dir", BLENDER_SEARCH_DIR))

            self._build_ui()
            self._update_addr()
            self._refresh_blenders(refit=False)
            self.var_port.trace_add("write", lambda *_: self._update_addr())
            self.var_bdir.trace_add("write", lambda *_: self._refresh_blenders(refit=True))

            sys.stdout = _Pipe(self._log_q, sys.__stdout__)
            sys.stderr = _Pipe(self._log_q, sys.__stderr__)
            self.after(100, self._drain_logs)
            self.protocol("WM_DELETE_WINDOW", self._on_close)
            self._fit()

        def _load_cfg(self):
            if os.path.exists(LAUNCHER_CFG_FILE):
                try:
                    with open(LAUNCHER_CFG_FILE, "r", encoding="utf-8") as f: return json.load(f)
                except Exception: pass
            return {}

        def _save_cfg(self):
            cfg = {"node_name": self.var_name.get().strip() or socket.gethostname(), "port": self.var_port.get().strip() or "9001", "password": self.var_pw.get(), "work_dir": self.var_workdir.get().strip() or "./helper_workfiles", "blender_dir": self.var_bdir.get().strip()}
            try:
                with open(LAUNCHER_CFG_FILE, "w", encoding="utf-8") as f: json.dump(cfg, f, indent=2)
            except Exception: pass

        def _fit(self):
            self.update_idletasks()
            w, h = self.winfo_reqwidth(), self.winfo_reqheight()
            self.minsize(w, h); self.geometry(f"{w}x{h}")

        def _render_logo(self, size=40, trans=False):
            img = tk.PhotoImage(width=size, height=size)
            bg_c, c_a, c_b, ink = hex_rgb(BG_HEADER), hex_rgb("#2563eb"), hex_rgb("#38bdf8"), hex_rgb("#131316")
            cx = cy = (size - 1) / 2.0
            hb, br, hc, cr, cs, hk, kr, ks = (size - 1.5) / 2.0, size * 0.14, size * 0.205, size * 0.045, size * 0.022, size * 0.095, size * 0.025, size * 0.021
            poffs, pin, pout, pr = (-size * 0.112, -size * 0.0375, size * 0.0375, size * 0.112), hc, size * 0.285, size * 0.017
            rows, tpix = [], []
            for py in range(size):
                rh = []
                for px in range(size):
                    ab = max(0.0, min(1.0, 0.5 - sd_rbox(px, py, cx, cy, hb, hb, br)))
                    if trans and ab < 0.35: rh.append(BG_HEADER); tpix.append((px, py)); continue
                    if ab <= 0.0: rh.append(BG_HEADER); continue
                    fill = rgb_lerp(c_a, c_b, ((px / max(1, size - 1)) * 0.55) + ((1.0 - py / max(1, size - 1)) * 0.45))
                    di = min(abs(sd_rbox(px, py, cx, cy, hc, hc, cr)) - cs, abs(sd_rbox(px, py, cx, cy, hk, hk, kr)) - ks)
                    for o in poffs:
                        di = min(di, sd_seg(px, py, cx + o, cy - pin, cx + o, cy - pout) - pr, sd_seg(px, py, cx + o, cy + pin, cx + o, cy + pout) - pr, sd_seg(px, py, cx - pin, cy + o, cx - pout, cy + o) - pr, sd_seg(px, py, cx + pin, cy + o, cx + pout, cy + o) - pr)
                    bp = rgb_lerp(fill, ink, max(0.0, min(1.0, 0.5 - di)))
                    fr = bp if trans else rgb_lerp(bg_c, bp, ab)
                    rh.append(f"#{int(round(fr[0])):02x}{int(round(fr[1])):02x}{int(round(fr[2])):02x}")
                rows.append("{" + " ".join(rh) + "}")
            img.put(" ".join(rows))
            for px, py in tpix: img.transparency_set(px, py, True)
            return img

        def _card(self, parent, title, color=TEXT_MUTED, badge=None, expand=False):
            c = tk.Frame(parent, bg=BG_CARD, highlightbackground=BORDER_SUBTLE, highlightthickness=1, padx=12, pady=8)
            c.pack(fill="both" if expand else "x", expand=expand, pady=(0, 7))
            top = tk.Frame(c, bg=BG_CARD); top.pack(fill="x", pady=(0, 5))
            tk.Label(top, text=title.upper(), font=(self.ui_font, 8, "bold"), fg=color, bg=BG_CARD).pack(side="left")
            if badge: tk.Label(top, text=badge, font=(self.mono_font, 7), fg=TEXT_DIM, bg=BG_CARD).pack(side="right")
            return c

        def _entry(self, parent, var, w=12, show=None):
            wrap = tk.Frame(parent, bg=BG_INPUT, highlightbackground=BORDER_SUBTLE, highlightthickness=1)
            ent = tk.Entry(wrap, textvariable=var, width=w, show=show or "", bg=BG_INPUT, fg=TEXT_PRIMARY, insertbackground=ACCENT_LIGHT, relief="flat", bd=0, font=(self.mono_font, 9))
            ent.pack(fill="x", expand=True, padx=7, pady=4)
            ent.bind("<FocusIn>", lambda _: wrap.config(highlightbackground=ACCENT_BASE))
            ent.bind("<FocusOut>", lambda _: wrap.config(highlightbackground=BORDER_SUBTLE))
            return wrap, ent

        def _btn(self, parent, text, cmd, bg="#27272a", fg=TEXT_BODY, hbg="#3f3f46", fs=8, px=9, py=3):
            b = tk.Button(parent, text=text, command=cmd, bg=bg, fg=fg, activebackground=hbg, activeforeground=TEXT_PRIMARY, relief="flat", bd=0, cursor="hand2", font=(self.ui_font, fs, "bold"), padx=px, pady=py)
            b.bind("<Enter>", lambda _: b.config(bg=hbg)); b.bind("<Leave>", lambda _: b.config(bg=bg))
            return b

        def _build_ui(self):
            hdr = tk.Frame(self, bg=BG_HEADER, padx=14, pady=9); hdr.pack(fill="x")
            tk.Frame(self, bg=BORDER_SUBTLE, height=1).pack(fill="x")
            self._logo_img = self._render_logo(40)
            tk.Label(hdr, image=self._logo_img, bg=BG_HEADER, bd=0).pack(side="left", padx=(0, 11))
            tc = tk.Frame(hdr, bg=BG_HEADER); tc.pack(side="left", fill="x", expand=True)
            rt = tk.Frame(tc, bg=BG_HEADER); rt.pack(anchor="w")
            tk.Label(rt, text="WDSHelper", font=(self.ui_font, 14, "bold"), fg=TEXT_PRIMARY, bg=BG_HEADER).pack(side="left")
            tk.Label(tc, text=f"Helper IP: {self.lan_ip}  |  Render Worker", font=(self.mono_font, 8), fg=TEXT_MUTED, bg=BG_HEADER).pack(anchor="w", pady=(1, 0))

            body = tk.Frame(self, bg=BG_MAIN, padx=12, pady=10); body.pack(fill="both", expand=True)

            c1 = self._card(body, "Node Identity & Security", TEXT_MUTED, "Auth required")
            r1 = tk.Frame(c1, bg=BG_CARD); r1.pack(fill="x", pady=(0, 6))
            r1.columnconfigure(0, weight=3); r1.columnconfigure(1, weight=1)
            tk.Label(r1, text="Node Name", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).grid(row=0, column=0, sticky="w", pady=(0, 2))
            self._entry(r1, self.var_name, 22)[0].grid(row=1, column=0, sticky="ew", padx=(0, 8))
            tk.Label(r1, text="Port", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).grid(row=0, column=1, sticky="w", pady=(0, 2))
            self._entry(r1, self.var_port, 8)[0].grid(row=1, column=1, sticky="ew")

            tk.Label(c1, text="Helper Password (for master dashboard connection)", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).pack(anchor="w", pady=(0, 2))
            pr = tk.Frame(c1, bg=BG_CARD); pr.pack(fill="x")
            pw_w, self.pw_ent = self._entry(pr, self.var_pw, 24, show="•"); pw_w.pack(side="left", fill="x", expand=True)
            self.btn_pw = self._btn(pr, "Show", self._toggle_pw, px=10, py=4); self.btn_pw.pack(side="left", padx=(6, 0))

            c2 = self._card(body, "Storage & Blender", TEXT_MUTED, "Worker paths")
            tk.Label(c2, text="Workfolder", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).pack(anchor="w", pady=(0, 2))
            wr = tk.Frame(c2, bg=BG_CARD); wr.pack(fill="x", pady=(0, 6))
            self._entry(wr, self.var_workdir, 32)[0].pack(side="left", fill="x", expand=True)
            self._btn(wr, "...", lambda: self._browse(self.var_workdir), px=9, py=4).pack(side="left", padx=(5, 0))

            tk.Label(c2, text="Blender Directory", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).pack(anchor="w", pady=(0, 2))
            br = tk.Frame(c2, bg=BG_CARD); br.pack(fill="x", pady=(0, 6))
            self._entry(br, self.var_bdir, 36)[0].pack(side="left", fill="x", expand=True)
            self._btn(br, "...", lambda: self._browse(self.var_bdir), px=9, py=4).pack(side="left", padx=(5, 0))

            bh = tk.Frame(c2, bg=BG_CARD); bh.pack(fill="x", pady=(0, 2))
            tk.Label(bh, text="Detected Blenders", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).pack(side="left")
            self.lbl_bcnt = tk.Label(bh, text="0 found", font=(self.mono_font, 7), fg=TEXT_DIM, bg=BG_CARD); self.lbl_bcnt.pack(side="right")
            blw = tk.Frame(c2, bg=BG_INPUT, highlightbackground=BORDER_SUBTLE, highlightthickness=1, padx=8, pady=4); blw.pack(fill="x")
            self.bl_scroll = tk.Scrollbar(blw, orient="vertical")
            self.bl_list = tk.Text(blw, width=46, height=2, bg=BG_INPUT, fg=TEXT_BODY, relief="flat", bd=0, highlightthickness=0, exportselection=False, cursor="arrow", wrap="none", yscrollcommand=self.bl_scroll.set)
            self.bl_scroll.config(command=self.bl_list.yview); self.bl_list.pack(side="left", fill="x", expand=True)
            self.bl_list.tag_configure("dot", foreground=TEXT_MUTED, font=(self.ui_font, 8))
            self.bl_list.tag_configure("name", foreground=TEXT_PRIMARY, font=(self.ui_font, 8, "bold"))
            self.bl_list.tag_configure("path", foreground=TEXT_DIM, font=(self.mono_font, 8))
            self.bl_list.tag_configure("none", foreground=TEXT_MUTED, font=(self.mono_font, 8))

            c3 = self._card(body, "Helper Control & Console", TEXT_MUTED, expand=True)
            crow = tk.Frame(c3, bg=BG_CARD); crow.pack(fill="x", pady=(0, 6))
            self.btn_start = tk.Button(crow, text="▶  START HELPER", command=self._toggle_helper, bg=ACCENT_HOVER, fg=TEXT_PRIMARY, activebackground=ACCENT_BASE, activeforeground=TEXT_PRIMARY, relief="flat", bd=0, cursor="hand2", font=(self.ui_font, 9, "bold"), padx=14, pady=6)
            self.btn_start.pack(side="left")
            self.lbl_hint = tk.Label(crow, text="Stopped — Ready to accept jobs", font=(self.mono_font, 8), fg=TEXT_DIM, bg=BG_CARD); self.lbl_hint.pack(side="left", padx=(10, 0))
            cw = tk.Frame(c3, bg=BG_CONSOLE, highlightbackground=BORDER_SUBTLE, highlightthickness=1, padx=8, pady=5); cw.pack(fill="both", expand=True)
            self.console = tk.Text(cw, height=4, width=46, bg=BG_CONSOLE, fg=TEXT_BODY, insertbackground=TEXT_BODY, relief="flat", bd=0, font=(self.mono_font, 8), wrap="word", state="disabled")
            self.console.pack(fill="both", expand=True)

            dbar = tk.Frame(body, bg=BG_BAR, highlightbackground=BORDER_SUBTLE, highlightthickness=1, padx=12, pady=8); dbar.pack(fill="x")
            ld = tk.Frame(dbar, bg=BG_BAR); ld.pack(side="left", fill="x", expand=True)
            ta = tk.Frame(ld, bg=BG_BAR); ta.pack(anchor="w")
            tk.Label(ta, text="CONNECT ADDRESS", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD, padx=7, pady=1).pack(side="left", padx=(0, 9))
            self.lbl_addr = tk.Label(ta, text=f"{self.lan_ip}:9001", font=(self.mono_font, 10, "bold"), fg=TEXT_PRIMARY, bg=BG_BAR, cursor="hand2"); self.lbl_addr.pack(side="left")
            self.lbl_addr.bind("<Button-1>", lambda _: self._copy_addr())
            tk.Label(ld, text="Paste this address in WDSRender Dashboard → Nodes", font=(self.ui_font, 7), fg=TEXT_MUTED, bg=BG_BAR).pack(anchor="w", pady=(2, 0))
            self._btn(dbar, "Copy", self._copy_addr, ACCENT_HOVER, TEXT_PRIMARY, ACCENT_BASE, px=12, py=5).pack(side="right")

        def _toggle_pw(self):
            self.show_pw = not self.show_pw
            self.pw_ent.config(show="" if self.show_pw else "•")
            self.btn_pw.config(text="Hide" if self.show_pw else "Show")

        def _browse(self, var):
            d = filedialog.askdirectory(initialdir=var.get() or ".")
            if d: var.set(d)

        def _update_addr(self):
            self.lbl_addr.config(text=f"{self.lan_ip}:{self.var_port.get().strip() or '9001'}")

        def _refresh_blenders(self, refit=True):
            bdir = self.var_bdir.get().strip()
            bl = list(get_installed_blenders(bdir).items())
            if bl and bl[0][0] == "Blender (Not Found)": bl = []
            self.lbl_bcnt.config(text=f"{len(bl)} found")
            self.bl_list.config(state="normal"); self.bl_list.delete("1.0", "end")
            if not bl:
                self.bl_list.config(height=1); self.bl_list.insert("end", "No Blender installations found in directory.", "none"); self.bl_scroll.pack_forget()
            else:
                self.bl_list.config(height=min(4, len(bl)))
                for i, (n, p) in enumerate(bl):
                    if i > 0: self.bl_list.insert("end", "\n")
                    try:
                        dp = os.path.relpath(p, bdir) if bdir and os.path.isdir(bdir) else p
                        if dp.startswith(".."): dp = p
                    except ValueError: dp = p
                    self.bl_list.insert("end", "● ", "dot"); self.bl_list.insert("end", f"{n}  ", "name"); self.bl_list.insert("end", dp, "path")
                if len(bl) > 4: self.bl_scroll.pack(side="right", fill="y")
                else: self.bl_scroll.pack_forget()
            self.bl_list.config(state="disabled")
            if refit: self._fit()

        def _copy_addr(self):
            self.clipboard_clear(); self.clipboard_append(self.lbl_addr.cget("text"))
            self._log_q.put(f"[UI] Copied address: {self.lbl_addr.cget('text')}\n")

        def _drain_logs(self):
            lines = []
            while not self._log_q.empty():
                try: lines.append(self._log_q.get_nowait())
                except queue.Empty: break
            if lines:
                self.console.config(state="normal"); self.console.insert("end", "".join(lines))
                if int(self.console.index("end-1c").split(".")[0]) > 400: self.console.delete("1.0", "100.0")
                self.console.see("end"); self.console.config(state="disabled")
            self.after(100, self._drain_logs)

        def _toggle_helper(self):
            if not self.helper_running:
                self._save_cfg()
                port = int(self.var_port.get().strip() or "9001")
                start_wds_helper(self.var_name.get(), port, self.var_pw.get(), self.var_workdir.get().strip() or "./helper_workfiles", self.var_bdir.get().strip())
                self.helper_running = True
                self.btn_start.config(text="■  STOP HELPER", bg=ROSE_HOVER, activebackground=ROSE)
                self.lbl_hint.config(text=f"Online on 0.0.0.0:{port}", fg=TEXT_BODY)
            else:
                stop_wds_helper()
                self.helper_running = False
                self.btn_start.config(text="▶  START HELPER", bg=ACCENT_HOVER, activebackground=ACCENT_BASE)
                self.lbl_hint.config(text="Stopped — Ready to accept jobs", fg=TEXT_DIM)

        def _on_close(self):
            self._save_cfg()
            stop_wds_helper()
            self.destroy()

    WDSHelperGUI().mainloop()


if __name__ == '__main__':
    if "--nogui" in sys.argv:
        parser = argparse.ArgumentParser(description="WDSRender Distributed Helper Node")
        parser.add_argument("--port", type=int, default=DEFAULT_PORT)
        parser.add_argument("--password", type=str, default="")
        parser.add_argument("--nogui", action="store_true")
        args = parser.parse_args()
        start_wds_helper(socket.gethostname(), args.port, args.password, WORK_DIR, BLENDER_SEARCH_DIR)
        try:
            while True: time.sleep(1)
        except KeyboardInterrupt:
            stop_wds_helper()
    else:
        run_helper_gui()
