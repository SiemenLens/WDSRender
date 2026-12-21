import glob
import json
import os
import platform
import re
import shutil
import subprocess
import urllib.error
import urllib.request
import uuid
from datetime import datetime, timezone

try:
    import imageio_ffmpeg
    _HAS_IMAGEIO_FFMPEG = True
except ImportError:
    _HAS_IMAGEIO_FFMPEG = False


PLUGIN_INFO = {
    "name": "Discord Webhook Notifier",
    "hook": "on_render_done",
    "description": "Sends an embed + image/MP4 preview to Discord when a render finishes.",
    "params": [
        {
            "key": "webhook_url",
            "label": "Discord Webhook URL",
            "type": "str",
            "default": "",
        },
        {
            "key": "username",
            "label": "Bot Display Name (optional)",
            "type": "str",
            "default": "",
        },
        {
            "key": "mention_text",
            "label": "Message / Mention (e.g. @everyone or <@USER_ID>)",
            "type": "str",
            "default": "",
        },
        {
            "key": "max_upload_mb",
            "label": "Max Upload Size MB (9.5 free / 45+ boosted)",
            "type": "num",
            "default": 9.5,
        },
        {
            "key": "attach_media",
            "label": "Attach rendered image or compressed MP4 preview",
            "type": "bool",
            "default": True,
        },
        {
            "key": "include_details",
            "label": "Include full render settings & node stats in embed",
            "type": "bool",
            "default": True,
        },
    ],
}


def _no_window_kwargs():
    if platform.system() == "Windows":
        return {"creationflags": 0x08000000}
    return {}


def _get_ffmpeg_exe():
    if _HAS_IMAGEIO_FFMPEG:
        try:
            exe = imageio_ffmpeg.get_ffmpeg_exe()
            if exe and os.path.exists(exe):
                return exe
        except Exception:
            pass
    return shutil.which("ffmpeg")


def _format_duration(seconds):
    if seconds is None:
        return "--:--"
    sec = max(0, int(round(float(seconds))))
    h = sec // 3600
    m = (sec % 3600) // 60
    s = sec % 60
    if h > 0:
        return f"{h:02d}:{m:02d}:{s:02d}"
    return f"{m:02d}:{s:02d}"


def _compress_image(job_id, image_path, preview_dir, max_bytes):
    if not image_path or not os.path.exists(image_path):
        return None
    if os.path.getsize(image_path) <= max_bytes:
        return image_path

    ffmpeg_exe = _get_ffmpeg_exe()
    if not ffmpeg_exe:
        return None

    discord_jpg = os.path.join(preview_dir, f"{job_id}_discord.jpg")
    for qscale in ("2", "5", "8", "12", "18"):
        try:
            subprocess.run(
                [ffmpeg_exe, "-y", "-i", image_path, "-q:v", qscale, discord_jpg],
                check=True,
                capture_output=True,
                text=True,
                **_no_window_kwargs(),
            )
            if os.path.exists(discord_jpg) and os.path.getsize(discord_jpg) <= max_bytes:
                return discord_jpg
        except Exception:
            break
    return None


def _create_discord_mp4(job_id, frame_files, preview_dir, max_bytes):
    ffmpeg_exe = _get_ffmpeg_exe()
    if not ffmpeg_exe or not frame_files:
        return None

    concat_file = os.path.join(preview_dir, f"{job_id}_discord_concat.txt")
    discord_mp4 = os.path.join(preview_dir, f"{job_id}_discord.mp4")

    if os.path.exists(discord_mp4):
        try:
            os.remove(discord_mp4)
        except OSError:
            pass

    fps = 24.0
    duration_sec = max(len(frame_files) / fps, 0.5)
    target_bits = max_bytes * 8 * 0.85
    initial_kbps = int(target_bits / duration_sec / 1000)
    initial_kbps = max(120, min(initial_kbps, 8000))

    with open(concat_file, "w", encoding="utf-8") as f:
        for file_path in frame_files:
            escaped = os.path.basename(file_path).replace("'", "'\\''")
            f.write(f"file '{escaped}'\n")
            f.write(f"duration {1.0 / fps}\n")
        last_escaped = os.path.basename(frame_files[-1]).replace("'", "'\\''")
        f.write(f"file '{last_escaped}'\n")

    attempts = [
        {"vf": "pad=ceil(iw/2)*2:ceil(ih/2)*2", "kbps": initial_kbps, "use_crf": True},
        {"vf": "scale=-2:'min(720,ih)',pad=ceil(iw/2)*2:ceil(ih/2)*2", "kbps": max(100, int(initial_kbps * 0.70)), "use_crf": False},
        {"vf": "scale=-2:'min(480,ih)',pad=ceil(iw/2)*2:ceil(ih/2)*2", "kbps": max(80, int(initial_kbps * 0.48)), "use_crf": False},
        {"vf": "scale=-2:'min(360,ih)',pad=ceil(iw/2)*2:ceil(ih/2)*2", "kbps": max(60, int(initial_kbps * 0.30)), "use_crf": False},
    ]

    try:
        for attempt in attempts:
            kbps = attempt["kbps"]
            cmd = [
                ffmpeg_exe, "-y",
                "-f", "concat",
                "-safe", "0",
                "-i", concat_file,
                "-vf", attempt["vf"],
                "-c:v", "libx264",
                "-preset", "medium",
            ]
            if attempt["use_crf"]:
                cmd.extend(["-crf", "22", "-maxrate", f"{kbps}k", "-bufsize", f"{kbps * 2}k"])
            else:
                cmd.extend(["-b:v", f"{kbps}k", "-maxrate", f"{kbps}k", "-bufsize", f"{kbps * 2}k"])

            cmd.extend([
                "-r", "24",
                "-pix_fmt", "yuv420p",
                "-movflags", "+faststart",
                discord_mp4,
            ])

            res = subprocess.run(
                cmd,
                cwd=preview_dir,
                capture_output=True,
                text=True,
                **_no_window_kwargs(),
            )
            if res.returncode == 0 and os.path.exists(discord_mp4) and os.path.getsize(discord_mp4) <= max_bytes:
                return discord_mp4

        return None
    finally:
        if os.path.exists(concat_file):
            try:
                os.remove(concat_file)
            except OSError:
                pass


def _build_embed(job, ctx, params, attachment_name=None, is_image=False, file_size_bytes=None):
    job_id = str(job.get("id", ""))
    job_name = str(job.get("name", "Unnamed"))
    s = job.get("settings", {})
    srv = ctx.get("server_settings", {})

    site_name = str(srv.get("site_name") or "WDSRender")
    blender_name = str(srv.get("blender_name") or "Default")
    host_label = str(srv.get("host_label") or "Self")

    orig_start = s.get("original_start_frame", s.get("start_frame", "Default"))
    end_frame = s.get("end_frame", "Default")
    is_anim = bool(s.get("is_animation", True))
    frames_str = f"{orig_start} - {end_frame}" if is_anim else f"Single Frame ({orig_start})"

    res_str = f"{s.get('res_x', 'Default')} x {s.get('res_y', 'Default')}"
    device = str(s.get("device", "GPU"))
    if device == "GPU":
        device_str = f"GPU ({s.get('gpu_engine', 'OPTIX')})"
    else:
        device_str = device

    participating = [
        ns.get("node_name", nid)
        for nid, ns in job.get("node_states", {}).items()
        if ns.get("frame_times") or ns.get("crashes")
    ]
    nodes_str = ", ".join(participating) if participating else host_label
    elapsed_str = _format_duration(job.get("elapsed_render_sec", 0))

    if params.get("include_details", True):
        flags = [
            f"Animation: {'Yes' if is_anim else 'No'}",
            f"Restart/Frame: {'Yes' if s.get('restart_per_frame') else 'No'}",
            f"FON Redirect: {'Yes' if s.get('redirect_fon') else 'No'}",
            f"Timeout: {s.get('timeout_min', 20)}m",
            f"Total Time: {elapsed_str}",
        ]
        if file_size_bytes is not None:
            flags.append(f"Upload Size: {file_size_bytes / (1024 * 1024):.2f} MB")

        fields = [
            {"name": "Job Code", "value": f"`{job_id}`", "inline": True},
            {"name": "Filename", "value": f"`{job_name}`", "inline": True},
            {"name": "Blender", "value": blender_name, "inline": True},
            {"name": "Renderer", "value": str(s.get("renderer", "Default")), "inline": True},
            {"name": "Device", "value": device_str, "inline": True},
            {"name": "Scene", "value": str(s.get("scene", "Default")), "inline": True},
            {"name": "Resolution", "value": res_str, "inline": True},
            {"name": "Samples", "value": str(s.get("samples", "Default")), "inline": True},
            {"name": "Frames", "value": frames_str, "inline": True},
            {"name": "Nodes Used", "value": nodes_str, "inline": False},
            {"name": "Pipeline Settings", "value": " | ".join(flags), "inline": False},
        ]
    else:
        fields = [
            {"name": "Job Code", "value": f"`{job_id}`", "inline": True},
            {"name": "Frames", "value": frames_str, "inline": True},
            {"name": "Total Time", "value": elapsed_str, "inline": True},
            {"name": "Nodes Used", "value": nodes_str, "inline": False},
        ]

    embed = {
        "title": f"Render Finished: {job_name}"[:256],
        "color": 0x57F287,
        "fields": fields,
        "footer": {"text": f"{site_name} Distributed Farm"},
        "timestamp": datetime.now(timezone.utc).isoformat(),
    }

    if is_image and attachment_name:
        embed["image"] = {"url": f"attachment://{attachment_name}"}

    return embed


def _post_webhook(webhook_url, payload, file_path=None):
    boundary = f"----WDSDiscordPlugin{uuid.uuid4().hex}"
    body = bytearray()

    body.extend(f"--{boundary}\r\n".encode("utf-8"))
    body.extend(b'Content-Disposition: form-data; name="payload_json"\r\n')
    body.extend(b"Content-Type: application/json\r\n\r\n")
    body.extend(json.dumps(payload).encode("utf-8"))
    body.extend(b"\r\n")

    if file_path and os.path.exists(file_path):
        filename_only = os.path.basename(file_path)
        lower = filename_only.lower()
        if lower.endswith(".mp4"):
            mime_type = "video/mp4"
        elif lower.endswith((".jpg", ".jpeg")):
            mime_type = "image/jpeg"
        else:
            mime_type = "image/png"

        body.extend(f"--{boundary}\r\n".encode("utf-8"))
        body.extend(
            f'Content-Disposition: form-data; name="files[0]"; filename="{filename_only}"\r\n'.encode("utf-8")
        )
        body.extend(f"Content-Type: {mime_type}\r\n\r\n".encode("utf-8"))
        with open(file_path, "rb") as f:
            body.extend(f.read())
        body.extend(b"\r\n")

    body.extend(f"--{boundary}--\r\n".encode("utf-8"))

    req = urllib.request.Request(webhook_url, data=bytes(body), method="POST")
    req.add_header("Content-Type", f"multipart/form-data; boundary={boundary}")
    req.add_header("User-Agent", "WDSRenderDiscordPlugin/1.0")

    try:
        with urllib.request.urlopen(req, timeout=120) as resp:
            return resp.status
    except urllib.error.HTTPError as e:
        err_body = e.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"Discord HTTP {e.code}: {err_body}")


def on_render_done(job_snapshot, params, ctx):
    webhook_url = str(params.get("webhook_url", "")).strip()
    if not webhook_url or not webhook_url.startswith(("http://", "https://")):
        print("[Discord Plugin] Webhook URL is empty or invalid; skipping notification.")
        return

    job_id = str(job_snapshot.get("id", ""))
    preview_dir = ctx.get("preview_dir") or os.path.join(ctx.get("work_dir", "."), "previews")

    try:
        max_mb = float(params.get("max_upload_mb", 9.5) or 9.5)
    except (TypeError, ValueError):
        max_mb = 9.5
    max_bytes = max(512 * 1024, int(max_mb * 1024 * 1024))

    attach_media = bool(params.get("attach_media", True))
    upload_path = None
    is_image_upload = False
    temp_jpg = None

    if attach_media and os.path.isdir(preview_dir):
        frame_re = re.compile(rf"^{re.escape(job_id)}_\d+\.png$")
        frame_files = sorted(
            p for p in glob.glob(os.path.join(preview_dir, f"{job_id}_*.png"))
            if frame_re.match(os.path.basename(p))
        )
        is_anim = bool(job_snapshot.get("settings", {}).get("is_animation", True))
        is_single = (not is_anim) or (len(frame_files) <= 1)

        if is_single:
            candidate = frame_files[-1] if frame_files else None
            if not candidate:
                for fb in (f"{job_id}_.png", f"{job_id}.png"):
                    fb_path = os.path.join(preview_dir, fb)
                    if os.path.exists(fb_path):
                        candidate = fb_path
                        break
            if candidate:
                upload_path = _compress_image(job_id, candidate, preview_dir, max_bytes)
                if upload_path:
                    is_image_upload = True
                    if upload_path.endswith("_discord.jpg"):
                        temp_jpg = upload_path
        else:
            upload_path = _create_discord_mp4(job_id, frame_files, preview_dir, max_bytes)
            if not upload_path:
                fb_path = os.path.join(preview_dir, f"{job_id}.png")
                upload_path = _compress_image(job_id, fb_path, preview_dir, max_bytes)
                if upload_path:
                    is_image_upload = True
                    if upload_path.endswith("_discord.jpg"):
                        temp_jpg = upload_path

    file_size = os.path.getsize(upload_path) if (upload_path and os.path.exists(upload_path)) else None
    attach_name = os.path.basename(upload_path) if upload_path else None

    embed = _build_embed(
        job_snapshot,
        ctx,
        params,
        attachment_name=attach_name,
        is_image=is_image_upload,
        file_size_bytes=file_size,
    )

    payload = {"embeds": [embed]}
    bot_name = str(params.get("username", "")).strip() or str(ctx.get("server_settings", {}).get("site_name") or "WDSRender")
    if bot_name:
        payload["username"] = bot_name[:80]

    mention = str(params.get("mention_text", "")).strip()
    if mention:
        payload["content"] = mention

    try:
        _post_webhook(webhook_url, payload, file_path=upload_path)
        print(f"[Discord Plugin] Sent notification for job {job_id} ({attach_name or 'embed only'}).")
    finally:
        if temp_jpg and os.path.exists(temp_jpg):
            try:
                os.remove(temp_jpg)
            except OSError:
                pass
