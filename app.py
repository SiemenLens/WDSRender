import os
import sys
import math
import ctypes
import importlib.util
import webbrowser
import gzip
import json
import time
import zipfile
import zlib
import threading
import subprocess
import re
import platform
import string
import shutil
import psutil
import glob
import queue
import copy
import uuid
import socket
import urllib.request
import urllib.error
import urllib.parse
from pathlib import Path
from datetime import datetime, timezone
from flask import Flask, render_template, request, jsonify, send_file, session, redirect, url_for
from functools import wraps
from werkzeug.utils import secure_filename
from werkzeug.serving import make_server

try:
    import imageio_ffmpeg
    FFMPEG_AVAILABLE = True
except ImportError:
    FFMPEG_AVAILABLE = False

if getattr(sys, "frozen", False):
    BUNDLE_DIR = getattr(sys, "_MEIPASS", os.path.dirname(sys.executable))
    APP_DIR = os.path.dirname(sys.executable)
else:
    BUNDLE_DIR = os.path.dirname(os.path.abspath(__file__))
    APP_DIR = BUNDLE_DIR

app = Flask(__name__, template_folder=os.path.join(BUNDLE_DIR, "templates"))

# --- CONFIGURATION ---
HOST_BIND = "0.0.0.0"
PORT = 9000
DEFAULT_HELPER_PORT = 9001
WORK_DIR = os.path.abspath(os.path.join(APP_DIR, "workfiles"))
BLENDER_SEARCH_DIR = r"C:\Program Files\Blender Foundation" if platform.system() == "Windows" else "/opt"
ALLOW_SERVER_EXPLORER = False
ENABLE_SELF_NODE = True
PLUGINS_DIR = os.path.abspath(os.path.join(APP_DIR, "plugins"))
LAUNCHER_CFG_FILE = os.path.join(APP_DIR, "wdsserver_config.json")
PLUGINS_CFG_FILE = os.path.join(PLUGINS_DIR, "plugins_config.json")
NODES_FILE = os.path.join(WORK_DIR, "nodes.json")
CACHE_FILE = os.path.join(WORK_DIR, "queue_cache.json")
SETTINGS_FILE = os.path.join(WORK_DIR, "server_settings.json")
FOLDERS_FILE = os.path.join(WORK_DIR, "folders.json")
app.secret_key = 'blender_super_secret_key_123'
PIN_CODE = "4321"
MAX_PACKAGE_BYTES = 2 * 1024 * 1024 * 1024

DEFAULT_UI_VISIBILITY = {
    "show_hardware_bar": True,
    "show_system_status_pill": True,
    "show_render_all_btn": True,
    "show_job_id": True,
    "show_download_buttons": True,
    "show_frame_matrix": True,
    "show_node_stats": True,
    "show_video_preview": True,
    "show_proj_btn_settings": True,
    "show_proj_btn_folder": True,
    "show_proj_btn_render_ctrl": True,
    "show_proj_btn_delete": True,
    "show_proj_dl_blend": True,
    "show_proj_dl_fon": True,
    "show_proj_dl_zip": True,
    "show_proj_gen_mp4": True,
    "show_prop_renderer": True,
    "show_prop_nodes": True,
    "show_prop_resolution": True,
    "show_prop_device": True,
    "show_prop_timeout": True,
    "show_prop_scene_camera": True,
    "show_prop_frames": True,
    "show_prop_samples": True,
    "show_prop_anim": True,
    "show_prop_rpf": True,
    "show_prop_fon": True,
}

server_settings = {}
server_settings_version = 1
folders_list = []
ip_prefs = {}
folders_version = 1

# --- BLENDER EXECUTABLE DISCOVERY ---
def get_installed_blenders(custom_dir=None):
    blenders = {}
    search_dirs = []
    if custom_dir and os.path.isdir(custom_dir):
        search_dirs.append(custom_dir)
    else:
        search_dirs.extend([BLENDER_SEARCH_DIR, r"C:\Program Files\Blender Foundation", r"D:\Program Files\Blender Foundation"])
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

AVAILABLE_BLENDERS = get_installed_blenders()
DEFAULT_BLENDER_NAME = list(AVAILABLE_BLENDERS.keys())[0] if AVAILABLE_BLENDERS else "System Default"
DEFAULT_BLENDER_CMD = list(AVAILABLE_BLENDERS.values())[0] if AVAILABLE_BLENDERS else "blender"
ANALYZE_SCRIPT = ""

def init_work_dir(target_dir=None):
    global WORK_DIR, NODES_FILE, CACHE_FILE, SETTINGS_FILE, FOLDERS_FILE, ANALYZE_SCRIPT
    if target_dir:
        WORK_DIR = os.path.abspath(target_dir)
    NODES_FILE = os.path.join(WORK_DIR, "nodes.json")
    CACHE_FILE = os.path.join(WORK_DIR, "queue_cache.json")
    SETTINGS_FILE = os.path.join(WORK_DIR, "server_settings.json")
    FOLDERS_FILE = os.path.join(WORK_DIR, "folders.json")
    for sub in ("uploads", "extracts", "previews", "outputs", "scripts", "packages"):
        os.makedirs(os.path.join(WORK_DIR, sub), exist_ok=True)
    os.makedirs(PLUGINS_DIR, exist_ok=True)
    ANALYZE_SCRIPT = os.path.join(WORK_DIR, "scripts", "analyze.py")
    with open(ANALYZE_SCRIPT, "w", encoding="utf-8") as f:
        f.write(_ANALYZE_CODE)

# Global State
state_lock = threading.RLock()
cache_write_lock = threading.Lock()
render_worker_wakeup = threading.Event()

queue_jobs = {}
queue_order = []
trash_jobs = {}
trash_order = []
current_render_id = None
is_rendering = False
active_tasks = {}  # task_id -> {"id", "job_id", "type", "label", "detail", "progress", "status", "error", "download_url", "updated_at", "finished_at"}

# Local ("self") active execution state
self_active_process = None
self_persistent_session = None  # {"job_id", "settings_sig", "proc", "server_sock", "conn", "log_q", "ipc_buf"}

# Node Registry ("self" + helper nodes)
nodes_registry = {}
nodes_order = []


# --- BLENDER SCRIPTS ---
_ANALYZE_CODE = """import bpy, json, sys, traceback

try:
    argv = sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else []
    target_scene = argv[0] if argv else "Default"
    scene = bpy.data.scenes[target_scene] if (target_scene != "Default" and target_scene in bpy.data.scenes) else bpy.context.scene

    if scene.render.engine == 'CYCLES' and hasattr(scene, 'cycles'):
        samples = scene.cycles.samples
    elif hasattr(scene, 'eevee') and hasattr(scene.eevee, 'taa_render_samples'):
        samples = scene.eevee.taa_render_samples
    else:
        samples = 64

    scene_cameras = {}
    scene_active_cameras = {}
    for s in bpy.data.scenes:
        cams = [obj.name for obj in s.objects if obj.type == 'CAMERA']
        if s.camera and s.camera.name not in cams:
            cams.insert(0, s.camera.name)
        scene_cameras[s.name] = cams
        scene_active_cameras[s.name] = s.camera.name if s.camera else "Default"

    data = {
        "scenes": [s.name for s in bpy.data.scenes],
        "active_scene": scene.name,
        "scene_cameras": scene_cameras,
        "scene_active_cameras": scene_active_cameras,
        "active_camera": scene.camera.name if scene.camera else "Default",
        "start_frame": scene.frame_start,
        "end_frame": scene.frame_end,
        "renderer": scene.render.engine,
        "samples": samples,
        "res_x": scene.render.resolution_x,
        "res_y": scene.render.resolution_y
    }
    print("---ANALYZE_START---", flush=True)
    print(json.dumps(data), flush=True)
    print("---ANALYZE_END---", flush=True)
except Exception:
    print("---ANALYZE_ERROR---", flush=True)
    print(traceback.format_exc(), flush=True)
    sys.exit(1)
"""


# --- HELPER FUNCTIONS ---
_win_gpu_lock = threading.Lock()
_win_gpu_cache = {"ts": 0.0, "refreshing": False, "gpu_load": None, "gpu_temp": None}


def _subprocess_no_window_kwargs():
    if platform.system() == "Windows":
        return {"creationflags": 0x08000000}
    return {}


def _find_nvidia_smi():
    candidates = [
        shutil.which("nvidia-smi"),
        r"C:\Windows\System32\nvidia-smi.exe",
        r"C:\Program Files\NVIDIA Corporation\NVSMI\nvidia-smi.exe",
    ]
    for path in candidates:
        if path and os.path.exists(path):
            return path
    return None


def _refresh_windows_gpu_sensors_worker():
    ps_script = (
        "$out = @{ gpu_load = $null; gpu_temp = $null }; "
        "foreach ($ns in @('root/LibreHardwareMonitor','root/OpenHardwareMonitor')) { "
        "try { $sensors = Get-CimInstance -Namespace $ns -ClassName Sensor -ErrorAction Stop; "
        "foreach ($s in $sensors) { "
        "$n = [string]$s.Name; $p = [string]$s.Parent; "
        "if ($s.SensorType -eq 'Temperature' -and $s.Value -gt 10 -and $s.Value -lt 125) { "
        "if ($null -eq $out.gpu_temp -and ($p -match 'gpu' -or $n -match 'GPU Core|GPU Hot Spot|GPU')) { $out.gpu_temp = [int][math]::Round($s.Value) } "
        "}; "
        "if ($s.SensorType -eq 'Load' -and ($p -match 'gpu' -or $n -match 'GPU Core|D3D 3D')) { "
        "$v = [int][math]::Min(100, [math]::Max(0, [math]::Round($s.Value))); "
        "if ($null -eq $out.gpu_load -or $v -gt $out.gpu_load) { $out.gpu_load = $v } "
        "} } } catch {} }; "
        "if ($null -eq $out.gpu_load) { try { "
        "$eng = Get-CimInstance -Namespace 'root/CIMV2' -ClassName Win32_PerfFormattedData_GPUPerformanceCounters_GPUEngine -ErrorAction Stop; "
        "$buckets = @{}; "
        "foreach ($e in $eng) { if ($e.Name -match 'luid_(0x[0-9a-fA-F]+_0x[0-9a-fA-F]+).*engtype_([^_]+)') { "
        "$k = $Matches[1] + '_' + $Matches[2]; "
        "$buckets[$k] = [double]$buckets[$k] + [double]$e.UtilizationPercentage } }; "
        "if ($buckets.Count -gt 0) { $maxv = ($buckets.Values | Measure-Object -Maximum).Maximum; "
        "$out.gpu_load = [int][math]::Min(100, [math]::Max(0, [math]::Round($maxv))) } "
        "} catch {} }; "
        "$out | ConvertTo-Json -Compress"
    )
    gpu_l, gpu_t = None, None
    try:
        ps_exe = shutil.which("powershell") or r"C:\Windows\System32\WindowsPowerShell\v1.0\powershell.exe"
        if os.path.exists(ps_exe) or shutil.which("powershell"):
            raw = subprocess.check_output(
                [ps_exe, "-NoProfile", "-ExecutionPolicy", "Bypass", "-Command", ps_script],
                text=True,
                stderr=subprocess.DEVNULL,
                timeout=8.0,
                **_subprocess_no_window_kwargs(),
            ).strip()
            if raw:
                parsed = json.loads(raw)
                gpu_l = parsed.get("gpu_load")
                gpu_t = parsed.get("gpu_temp")
    except Exception:
        pass

    with _win_gpu_lock:
        _win_gpu_cache["ts"] = time.time()
        _win_gpu_cache["gpu_load"] = gpu_l
        _win_gpu_cache["gpu_temp"] = gpu_t
        _win_gpu_cache["refreshing"] = False


def _get_windows_gpu_sensors_cached():
    if platform.system() != "Windows":
        return {}
    now = time.time()
    with _win_gpu_lock:
        if (now - _win_gpu_cache["ts"]) >= 4.0 and not _win_gpu_cache["refreshing"]:
            _win_gpu_cache["refreshing"] = True
            threading.Thread(target=_refresh_windows_gpu_sensors_worker, daemon=True).start()
        return dict(_win_gpu_cache)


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


def collect_local_sysinfo():
    cpu_load = psutil.cpu_percent(interval=None)
    mem = psutil.virtual_memory()
    disk = psutil.disk_usage(os.path.abspath(WORK_DIR))

    gpu_load, gpu_temp = 0, 0
    gpu_name = None
    gpu_found = False

    # 1. NVIDIA via nvidia-smi (supports multi-GPU & full install paths)
    smi_exe = _find_nvidia_smi()
    if smi_exe:
        try:
            res = subprocess.check_output(
                [smi_exe, '--query-gpu=utilization.gpu,temperature.gpu,name', '--format=csv,noheader,nounits'],
                text=True,
                stderr=subprocess.DEVNULL,
                timeout=2,
                **_subprocess_no_window_kwargs(),
            )
            best_load, best_temp, best_name = -1, 0, None
            for line in res.strip().splitlines():
                parts = [p.strip() for p in line.split(',')]
                if len(parts) >= 2:
                    try:
                        u = int(float(parts[0]))
                    except Exception:
                        u = 0
                    try:
                        t = int(float(parts[1]))
                    except Exception:
                        t = 0
                    nm = ', '.join(parts[2:]).strip() if len(parts) >= 3 else None
                    if u > best_load:
                        best_load, best_temp, best_name = u, t, nm
                        gpu_found = True
            if gpu_found:
                gpu_load, gpu_temp = max(0, best_load), max(0, best_temp)
                if best_name:
                    gpu_name = _clean_hw_name(best_name, "GPU")
        except Exception:
            pass

    # 2. NVIDIA fallback via pynvml if installed
    if not gpu_found:
        try:
            import pynvml
            pynvml.nvmlInit()
            cnt = pynvml.nvmlDeviceGetCount()
            best_load, best_temp, best_name = -1, 0, None
            for idx in range(cnt):
                h = pynvml.nvmlDeviceGetHandleByIndex(idx)
                u = int(pynvml.nvmlDeviceGetUtilizationRates(h).gpu)
                t = int(pynvml.nvmlDeviceGetTemperature(h, pynvml.NVML_TEMPERATURE_GPU))
                raw_nm = pynvml.nvmlDeviceGetName(h)
                nm = raw_nm.decode("utf-8", errors="replace") if isinstance(raw_nm, bytes) else str(raw_nm)
                if u > best_load:
                    best_load, best_temp, best_name = u, t, nm
                    gpu_found = True
            pynvml.nvmlShutdown()
            if gpu_found:
                gpu_load, gpu_temp = max(0, best_load), max(0, best_temp)
                if best_name:
                    gpu_name = _clean_hw_name(best_name, "GPU")
        except Exception:
            pass

    # 3. Linux AMD/Intel sysfs fallback
    if not gpu_found and platform.system() == "Linux":
        try:
            for busy_file in glob.glob("/sys/class/drm/card*/device/gpu_busy_percent"):
                with open(busy_file, "r", encoding="utf-8") as bf:
                    val = int(float(bf.read().strip()))
                if val >= gpu_load:
                    gpu_load = val
                    gpu_found = True
                    dev_dir = os.path.dirname(busy_file)
                    for tf in glob.glob(os.path.join(dev_dir, "hwmon", "hwmon*", "temp1_input")):
                        with open(tf, "r", encoding="utf-8") as tfile:
                            gpu_temp = int(float(tfile.read().strip()) / 1000.0)
                        break
        except Exception:
            pass

    # 4. Windows WMI/PerfCounter fallback for AMD/Intel/fallback GPU stats
    if platform.system() == "Windows" and (not gpu_found or gpu_temp == 0):
        win_gpu = _get_windows_gpu_sensors_cached()
        if not gpu_found and win_gpu.get("gpu_load") is not None:
            gpu_load = int(win_gpu["gpu_load"])
        if gpu_temp == 0 and win_gpu.get("gpu_temp") is not None:
            gpu_temp = int(win_gpu["gpu_temp"])

    return {
        "cpu_name": _get_cpu_name(),
        "cpu_load": cpu_load,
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


def make_default_live_stats(crashes=0):
    return {
        "frame": "--",
        "tiles": "-- / --",
        "sample": "-- / --",
        "mem": "--",
        "peak_mem": "--",
        "time": "--:--.--",
        "remaining": "--:--.--",
        "crashes": crashes,
    }


def save_queue_cache():
    with state_lock:
        payload = {
            "version": 1,
            "saved_at": time.time(),
            "queue_order": list(queue_order),
            "queue_jobs": copy.deepcopy(queue_jobs),
            "trash_order": list(trash_order),
            "trash_jobs": copy.deepcopy(trash_jobs),
        }
    with cache_write_lock:
        try:
            tmp_file = CACHE_FILE + ".tmp"
            with open(tmp_file, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
            os.replace(tmp_file, CACHE_FILE)
        except Exception as e:
            print(f"[Cache] Failed to save queue_cache.json: {e}")


def load_queue_cache():
    if not os.path.exists(CACHE_FILE):
        return
    try:
        with open(CACHE_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
    except Exception as e:
        print(f"[Cache] Failed to load queue_cache.json: {e}")
        return

    loaded_jobs = data.get("queue_jobs", {})
    loaded_order = data.get("queue_order", [])
    loaded_trash = data.get("trash_jobs", {})
    loaded_trash_order = data.get("trash_order", [])
    if not isinstance(loaded_jobs, dict):
        return

    preview_dir = os.path.join(WORK_DIR, "previews")
    with state_lock:
        queue_jobs.clear()
        queue_order.clear()

        for jid, job in loaded_jobs.items():
            if not isinstance(job, dict):
                continue
            job.setdefault("id", jid)
            job.setdefault("name", "Unnamed")
            job.setdefault("filepath", "")
            job.setdefault("extract_root", None)
            job.setdefault("from_local", False)
            job.setdefault("source_zip", None)
            job.setdefault("package_zip", None)
            job.setdefault("blend_relpath", os.path.basename(job.get("filepath", "") or "scene.blend"))
            job.setdefault("status", "idle")
            job.setdefault("settings", {})
            job["settings"].setdefault("camera", "Default")
            job["settings"].setdefault("gpu_engine", "OPTIX")
            job["settings"].setdefault("available_scenes", [])
            job["settings"].setdefault("scene_cameras", {})
            job["settings"].setdefault("scene_active_cameras", {})
            job["settings"].setdefault("analyzed", bool(job["settings"].get("available_scenes")))
            job["settings"].pop("blender_name", None)
            job["settings"].pop("blender_cmd", None)
            job.setdefault("folders", [])
            job.setdefault("progress", 0)
            job.setdefault("logs", "")
            job.setdefault("frame_times", [])
            job.setdefault("frames", {})
            job.setdefault("node_states", {})
            job.setdefault("excluded_nodes", [])
            job.setdefault("render_started_at", None)
            job.setdefault("render_finished_at", None)
            job.setdefault("elapsed_render_sec", 0.0)
            job.setdefault("estimated_remaining_sec", None)
            job["active_node_count"] = 0
            job.setdefault("live_stats", make_default_live_stats(0))

            # Reconcile interrupted renders cleanly
            was_active = job["status"] in ("rendering", "queued")
            for fr in job["frames"].values():
                if fr.get("status") == "rendering":
                    fr["status"] = "waiting"
                    fr["node_id"] = None
                    fr["node_name"] = None
                    fr["started_at"] = None

            if was_active:
                job["status"] = "paused"
                job["logs"] += "\n[!] Server restarted; job paused with completed frames preserved.\n"

            for ns in job["node_states"].values():
                ns.setdefault("log_base_offset", 0)
                if ns.get("status") == "rendering":
                    ns["status"] = "paused" if job["status"] == "paused" else "idle"

            job["prepared"] = bool(job["frames"])

            mp4_path = os.path.join(preview_dir, f"{jid}.mp4")
            job["has_video"] = os.path.exists(mp4_path) and os.path.getsize(mp4_path) > 1024
            prev_path = os.path.join(preview_dir, f"{jid}.png")
            job["has_preview"] = bool(job.get("has_preview") or os.path.exists(prev_path))

            _sync_job_node_previews(job)
            update_job_progress_metrics(job)
            queue_jobs[jid] = job

        for jid in loaded_order:
            if jid in queue_jobs and jid not in queue_order:
                queue_order.append(jid)
        for jid in queue_jobs:
            if jid not in queue_order:
                queue_order.append(jid)

        trash_jobs.clear()
        trash_order.clear()
        if isinstance(loaded_trash, dict):
            for jid, tjob in loaded_trash.items():
                if isinstance(tjob, dict):
                    tjob.setdefault("id", jid)
                    tjob.setdefault("name", "Unnamed")
                    tjob.setdefault("settings", {})
                    tjob.setdefault("frames", {})
                    tjob.setdefault("folders", [])
                    tjob.setdefault("deleted_at", time.time())
                    trash_jobs[jid] = tjob
            for jid in loaded_trash_order:
                if jid in trash_jobs and jid not in trash_order:
                    trash_order.append(jid)
            for jid in trash_jobs:
                if jid not in trash_order:
                    trash_order.append(jid)

    print(f"[Cache] Restored {len(queue_jobs)} job(s) and {len(trash_jobs)} trashed job(s) from {CACHE_FILE}")


def _is_inside_work_subdir(path, subdir):
    if not path:
        return False
    base = os.path.normcase(os.path.abspath(os.path.join(WORK_DIR, subdir)))
    target = os.path.normcase(os.path.abspath(path))
    return target.startswith(base + os.sep)


def _dir_size_bytes(path):
    total = 0
    if not os.path.exists(path):
        return 0
    if os.path.isfile(path):
        try:
            return os.path.getsize(path)
        except OSError:
            return 0
    for root, _, files in os.walk(path):
        for fn in files:
            try:
                total += os.path.getsize(os.path.join(root, fn))
            except OSError:
                pass
    return total


def _get_protected_job_refs(exclude_jids=None, active_only=False):
    exclude = set(exclude_jids or [])
    protected_paths = set()
    protected_jids = set()
    stores = (queue_jobs,) if active_only else (queue_jobs, trash_jobs)
    with state_lock:
        for store in stores:
            for jid, j in store.items():
                if jid in exclude:
                    continue
                protected_jids.add(str(jid))
                for k in ("filepath", "source_zip", "extract_root", "package_zip"):
                    val = j.get(k)
                    if val:
                        protected_paths.add(os.path.normcase(os.path.abspath(val)))
    return protected_jids, protected_paths


def _collect_job_workfile_targets(job, protected_paths):
    jid = str(job.get("id", ""))
    safe_jid = secure_filename(jid)
    file_targets = set()
    dir_targets = set()

    if safe_jid:
        preview_dir = os.path.join(WORK_DIR, "previews")
        for p in glob.glob(os.path.join(preview_dir, f"{safe_jid}[._]*")):
            file_targets.add(os.path.abspath(p))
        for p in (
            os.path.join(preview_dir, f"{safe_jid}.png"),
            os.path.join(preview_dir, f"{safe_jid}.mp4"),
            os.path.join(WORK_DIR, "outputs", f"{safe_jid}_FON.zip"),
            os.path.join(WORK_DIR, "packages", f"{safe_jid}.zip"),
            os.path.join(WORK_DIR, "scripts", f"self_oneshot_{safe_jid}.py"),
            os.path.join(WORK_DIR, "scripts", f"self_persist_{safe_jid}.py"),
        ):
            if os.path.exists(p):
                file_targets.add(os.path.abspath(p))

        out_dir = os.path.join(WORK_DIR, "outputs", safe_jid)
        if os.path.isdir(out_dir):
            dir_targets.add(os.path.abspath(out_dir))

    pkg_zip = job.get("package_zip")
    if pkg_zip and _is_inside_work_subdir(pkg_zip, "packages") and os.path.exists(pkg_zip):
        file_targets.add(os.path.abspath(pkg_zip))

    ext_root = job.get("extract_root")
    if ext_root and _is_inside_work_subdir(ext_root, "extracts") and os.path.isdir(ext_root):
        if os.path.normcase(os.path.abspath(ext_root)) not in protected_paths:
            dir_targets.add(os.path.abspath(ext_root))

    for key in ("source_zip", "filepath"):
        p = job.get(key)
        if p and _is_inside_work_subdir(p, "uploads") and os.path.isfile(p):
            if os.path.normcase(os.path.abspath(p)) not in protected_paths:
                file_targets.add(os.path.abspath(p))

    return file_targets, dir_targets


def compute_job_disk_usage(job):
    _, protected_paths = _get_protected_job_refs(exclude_jids=[job.get("id")])
    files, dirs = _collect_job_workfile_targets(job, protected_paths)
    total = 0
    for f in files:
        if os.path.isfile(f):
            try:
                total += os.path.getsize(f)
            except OSError:
                pass
    for d in dirs:
        total += _dir_size_bytes(d)
    return total


def purge_job_workfiles(job, active_only_protection=False):
    _, protected_paths = _get_protected_job_refs(exclude_jids=[job.get("id")], active_only=active_only_protection)
    files, dirs = _collect_job_workfile_targets(job, protected_paths)
    freed = 0
    for f in files:
        if os.path.isfile(f):
            try:
                sz = os.path.getsize(f)
                os.remove(f)
                freed += sz
            except OSError:
                pass
    for d in dirs:
        if os.path.isdir(d):
            sz = _dir_size_bytes(d)
            try:
                shutil.rmtree(d)
                freed += sz
            except OSError:
                pass
    return freed


def _list_orphan_workfiles():
    protected_jids, protected_paths = _get_protected_job_refs(active_only=False)
    orphan_files = []
    orphan_dirs = []

    def _belongs_to_protected_jid(name):
        for jid in protected_jids:
            sj = secure_filename(jid)
            if sj and (name == sj or name.startswith(sj + "_") or name.startswith(sj + ".")):
                return True
        return False

    preview_dir = os.path.join(WORK_DIR, "previews")
    if os.path.isdir(preview_dir):
        for entry in os.scandir(preview_dir):
            if not _belongs_to_protected_jid(entry.name):
                orphan_files.append(entry.path) if entry.is_file() else orphan_dirs.append(entry.path)

    outputs_dir = os.path.join(WORK_DIR, "outputs")
    if os.path.isdir(outputs_dir):
        for entry in os.scandir(outputs_dir):
            if not _belongs_to_protected_jid(entry.name):
                orphan_files.append(entry.path) if entry.is_file() else orphan_dirs.append(entry.path)

    packages_dir = os.path.join(WORK_DIR, "packages")
    if os.path.isdir(packages_dir):
        for entry in os.scandir(packages_dir):
            if not _belongs_to_protected_jid(entry.name):
                orphan_files.append(entry.path) if entry.is_file() else orphan_dirs.append(entry.path)

    extracts_dir = os.path.join(WORK_DIR, "extracts")
    if os.path.isdir(extracts_dir):
        for entry in os.scandir(extracts_dir):
            norm = os.path.normcase(os.path.abspath(entry.path))
            is_used = any(p == norm or p.startswith(norm + os.sep) for p in protected_paths)
            if not is_used:
                orphan_files.append(entry.path) if entry.is_file() else orphan_dirs.append(entry.path)

    uploads_dir = os.path.join(WORK_DIR, "uploads")
    if os.path.isdir(uploads_dir):
        for entry in os.scandir(uploads_dir):
            norm = os.path.normcase(os.path.abspath(entry.path))
            if norm not in protected_paths:
                orphan_files.append(entry.path) if entry.is_file() else orphan_dirs.append(entry.path)

    scripts_dir = os.path.join(WORK_DIR, "scripts")
    if os.path.isdir(scripts_dir):
        for entry in os.scandir(scripts_dir):
            if entry.name == "analyze.py":
                continue
            rest = entry.name
            for prefix in ("self_oneshot_", "self_persist_"):
                if rest.startswith(prefix):
                    rest = rest[len(prefix):]
                    break
            if not _belongs_to_protected_jid(rest):
                if entry.is_file():
                    orphan_files.append(entry.path)

    return orphan_files, orphan_dirs


def compute_orphan_disk_usage():
    files, dirs = _list_orphan_workfiles()
    total = 0
    for f in files:
        try:
            total += os.path.getsize(f)
        except OSError:
            pass
    for d in dirs:
        total += _dir_size_bytes(d)
    return total, len(files) + len(dirs)


def purge_orphan_workfiles():
    files, dirs = _list_orphan_workfiles()
    freed = 0
    for f in files:
        try:
            sz = os.path.getsize(f)
            os.remove(f)
            freed += sz
        except OSError:
            pass
    for d in dirs:
        sz = _dir_size_bytes(d)
        try:
            shutil.rmtree(d)
            freed += sz
        except OSError:
            pass
    return freed


def get_job_preview_video_info(job_id):
    safe_jid = secure_filename(str(job_id))
    preview_dir = os.path.join(WORK_DIR, "previews")
    full_mp4 = os.path.join(preview_dir, f"{safe_jid}.mp4")
    discord_mp4 = os.path.join(preview_dir, f"{safe_jid}_discord.mp4")

    has_full = os.path.exists(full_mp4) and os.path.getsize(full_mp4) > 1024
    has_discord = os.path.exists(discord_mp4) and os.path.getsize(discord_mp4) > 1024

    source = None
    chosen = None
    if has_full:
        source = "full"
        chosen = full_mp4
    elif has_discord:
        source = "discord"
        chosen = discord_mp4

    mtime_ms = 0
    if chosen:
        try:
            mtime_ms = int(os.path.getmtime(chosen) * 1000)
        except OSError:
            mtime_ms = int(time.time() * 1000)

    return {
        "has_full": has_full,
        "has_discord": has_discord,
        "has_any": has_full or has_discord,
        "source": source,
        "mtime_ms": mtime_ms,
        "full_path": full_mp4,
        "discord_path": discord_mp4,
    }


def _parse_blender_version(name_str):
    m = re.search(r'(\d+)\.(\d+)(?:\.(\d+))?', str(name_str or ""))
    if not m:
        return None
    return (int(m.group(1)), int(m.group(2)), int(m.group(3) or 0))


def resolve_blender_for_node(blenders_dict, target_name):
    if not blenders_dict:
        return None, None, "none"
    if target_name in blenders_dict:
        return target_name, blenders_dict[target_name], "exact"
    target_ver = _parse_blender_version(target_name)
    if target_ver:
        parsed = []
        for k, v in blenders_dict.items():
            pv = _parse_blender_version(k)
            if pv:
                parsed.append((pv, k, v))
        higher = sorted([x for x in parsed if x[0] >= target_ver], key=lambda x: x[0])
        if higher:
            return higher[0][1], higher[0][2], "higher"
        lower = sorted([x for x in parsed if x[0] < target_ver], key=lambda x: x[0], reverse=True)
        if lower:
            return lower[0][1], lower[0][2], "lower"
    first_k = next(iter(blenders_dict))
    return first_k, blenders_dict[first_k], "fallback"


def get_blender_conflicts():
    target_name = server_settings.get("blender_name") or DEFAULT_BLENDER_NAME
    conflicts = []
    with state_lock:
        for nid in nodes_order:
            n = nodes_registry.get(nid)
            if not n or not n.get("enabled") or not n.get("online"):
                continue
            bdict = n.get("blenders") or {}
            chosen_name, _, match_kind = resolve_blender_for_node(bdict, target_name)
            if match_kind == "none":
                conflicts.append({"node_id": nid, "node_name": n["name"], "level": "error", "message": f"No Blender versions reported on {n['name']}."})
            elif match_kind == "lower":
                conflicts.append({"node_id": nid, "node_name": n["name"], "level": "warning", "message": f"{n['name']} only has older '{chosen_name}' (< {target_name})."})
            elif match_kind == "higher":
                conflicts.append({"node_id": nid, "node_name": n["name"], "level": "info", "message": f"{n['name']} will use newer '{chosen_name}' (>= {target_name})."})
    return conflicts


def _apply_server_settings_globals():
    global PIN_CODE, DEFAULT_HELPER_PORT, MAX_PACKAGE_BYTES, DEFAULT_BLENDER_NAME, DEFAULT_BLENDER_CMD
    PIN_CODE = str(server_settings.get("pin_code", PIN_CODE))
    try:
        DEFAULT_HELPER_PORT = max(1, min(65535, int(server_settings.get("default_helper_port", 9001))))
    except (TypeError, ValueError):
        DEFAULT_HELPER_PORT = 9001
    try:
        gb = float(server_settings.get("max_package_gb", 2.0))
        MAX_PACKAGE_BYTES = max(10 * 1024 * 1024, int(gb * 1024 * 1024 * 1024))
    except (TypeError, ValueError):
        MAX_PACKAGE_BYTES = 2 * 1024 * 1024 * 1024
    bname = server_settings.get("blender_name")
    if bname and bname in AVAILABLE_BLENDERS:
        DEFAULT_BLENDER_NAME = bname
        DEFAULT_BLENDER_CMD = AVAILABLE_BLENDERS[bname]
    if "self" in nodes_registry:
        nodes_registry["self"]["name"] = str(server_settings.get("host_label") or "Self / DAEPC-2")


def load_server_settings(launcher_overrides=None):
    global server_settings
    defaults = {
        "pin_code": PIN_CODE,
        "site_name": "WDSRender",
        "host_label": "Self / DAEPC-2",
        "accent_color": "blue",
        "blender_name": DEFAULT_BLENDER_NAME,
        "poll_interval_ms": 2000,
        "default_helper_port": DEFAULT_HELPER_PORT,
        "max_package_gb": 2.0,
        "auto_focus_active_render": True,
        "allow_server_explorer": ALLOW_SERVER_EXPLORER,
        "ui_visibility": dict(DEFAULT_UI_VISIBILITY),
    }
    loaded = {}
    if os.path.exists(SETTINGS_FILE):
        try:
            with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
                raw = json.load(f)
            if isinstance(raw, dict):
                loaded = raw
        except Exception as e:
            print(f"[Settings] Failed to load server_settings.json: {e}")

    with state_lock:
        merged = copy.deepcopy(defaults)
        for k, v in loaded.items():
            if k == "ui_visibility" and isinstance(v, dict):
                merged["ui_visibility"].update({vk: bool(vv) for vk, vv in v.items() if vk in DEFAULT_UI_VISIBILITY})
            elif k in merged:
                merged[k] = v
        if launcher_overrides:
            for k, v in launcher_overrides.items():
                if k in merged:
                    merged[k] = v
        server_settings = merged
        _apply_server_settings_globals()


def save_server_settings():
    with state_lock:
        payload = copy.deepcopy(server_settings)
    try:
        tmp_file = SETTINGS_FILE + ".tmp"
        with open(tmp_file, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=2)
        os.replace(tmp_file, SETTINGS_FILE)
    except Exception as e:
        print(f"[Settings] Failed to save server_settings.json: {e}")


def get_public_server_settings():
    with state_lock:
        pub = copy.deepcopy(server_settings)
        pub["allow_server_explorer"] = bool(ALLOW_SERVER_EXPLORER)
    pub.pop("pin_code", None)
    return pub


def get_client_ip():
    xff = request.headers.get("X-Forwarded-For", "")
    if xff:
        return xff.split(",")[0].strip()
    return request.remote_addr or "unknown"


def load_folders_config():
    global folders_list, ip_prefs
    loaded = {}
    if os.path.exists(FOLDERS_FILE):
        try:
            with open(FOLDERS_FILE, "r", encoding="utf-8") as f:
                raw = json.load(f)
            if isinstance(raw, dict):
                loaded = raw
        except Exception as e:
            print(f"[Folders] Failed to load folders.json: {e}")

    with state_lock:
        raw_folders = loaded.get("folders", [])
        folders_list = [
            {"id": str(f["id"]), "name": str(f["name"]), "created_at": f.get("created_at", 0)}
            for f in raw_folders
            if isinstance(f, dict) and f.get("id") and f.get("name")
        ]
        raw_prefs = loaded.get("ip_prefs", {})
        ip_prefs = raw_prefs if isinstance(raw_prefs, dict) else {}


def save_folders_config():
    with state_lock:
        payload = {
            "folders": copy.deepcopy(folders_list),
            "ip_prefs": copy.deepcopy(ip_prefs),
        }
    try:
        tmp_file = FOLDERS_FILE + ".tmp"
        with open(tmp_file, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=2)
        os.replace(tmp_file, FOLDERS_FILE)
    except Exception as e:
        print(f"[Folders] Failed to save folders.json: {e}")


def get_ip_prefs(ip):
    with state_lock:
        p = dict(ip_prefs.get(ip, {}))
        sel = str(p.get("selected_folder", "all") or "all")
        valid_ids = {f["id"] for f in folders_list}
        if sel != "all" and sel not in valid_ids:
            sel = "all"
        sort_mode = str(p.get("sort_mode", "normal") or "normal")
        if sort_mode not in ("normal", "upload_time", "name", "status", "engine"):
            sort_mode = "normal"
        sort_dir = str(p.get("sort_dir", "asc") or "asc")
        if sort_dir not in ("asc", "desc"):
            sort_dir = "asc"
        return {
            "selected_folder": sel,
            "sort_mode": sort_mode,
            "sort_dir": sort_dir,
            "active_only": bool(p.get("active_only", False)),
        }


def _find_latest_done_frame_for_node(job, node_id):
    best_fr = None
    best_key = (-1.0, -1)
    for fr in job.get("frames", {}).values():
        if fr.get("status") == "done" and fr.get("node_id") == node_id:
            k = (float(fr.get("finished_at") or 0.0), int(fr.get("frame") or 0))
            if k > best_key:
                best_key = k
                best_fr = fr
    return best_fr


def _sync_job_node_previews(job):
    jid = str(job.get("id", ""))
    safe_jid = secure_filename(jid)
    preview_dir = os.path.join(WORK_DIR, "previews")
    node_states = job.get("node_states", {})

    for fr in job.get("frames", {}).values():
        if fr.get("status") == "done" and fr.get("node_id"):
            nid = fr["node_id"]
            if nid not in node_states:
                get_or_create_node_state(job, nid)

    for nid, ns in node_states.items():
        safe_nid = secure_filename(str(nid))
        node_prev = os.path.join(preview_dir, f"{safe_jid}_node_{safe_nid}.png")
        if os.path.exists(node_prev) and os.path.getsize(node_prev) > 0:
            ns["has_preview"] = True
            if not ns.get("preview_ts"):
                try:
                    ns["preview_ts"] = int(os.path.getmtime(node_prev) * 1000)
                except OSError:
                    ns["preview_ts"] = int(time.time() * 1000)
            job["has_preview"] = True
            continue

        latest_fr = _find_latest_done_frame_for_node(job, nid)
        if latest_fr is not None:
            fr_path = _find_frame_png_path(jid, int(latest_fr["frame"]))
            if fr_path and os.path.exists(fr_path) and os.path.getsize(fr_path) > 0:
                ns["has_preview"] = True
                if not ns.get("preview_ts"):
                    ns["preview_ts"] = int((latest_fr.get("finished_at") or os.path.getmtime(fr_path)) * 1000)
                job["has_preview"] = True
                continue

        ns["has_preview"] = False


def load_nodes_config():
    with state_lock:
        nodes_registry.clear()
        nodes_order.clear()

        self_enabled = bool(ENABLE_SELF_NODE)
        saved_helpers = []

        if os.path.exists(NODES_FILE):
            try:
                with open(NODES_FILE, "r", encoding="utf-8") as f:
                    data = json.load(f)
                saved_helpers = data.get("helpers", [])
            except Exception as e:
                print(f"[Nodes] Failed to load nodes.json: {e}")

        nodes_registry["self"] = {
            "id": "self",
            "name": str(server_settings.get("host_label") or "Self / DAEPC-2"),
            "address": "local",
            "is_self": True,
            "enabled": self_enabled,
            "online": True,
            "busy": False,
            "helper_reports_busy": False,
            "current_job_id": None,
            "current_frame": None,
            "stop_after_frame": False,
            "force_stopped": False,
            "cancel_cooldown_until": 0.0,
            "offline_strikes": 0,
            "last_log_offset": 0,
            "last_preview_seq": 0,
            "last_assigned_job_id": None,
            "sysinfo": collect_local_sysinfo(),
            "blenders": AVAILABLE_BLENDERS,
            "last_seen": time.time(),
        }
        nodes_order.append("self")

        for h in saved_helpers:
            nid = h.get("id")
            addr = h.get("address")
            if not nid or not addr or nid == "self":
                continue
            nodes_registry[nid] = {
                "id": nid,
                "name": h.get("name", addr),
                "address": addr,
                "password": h.get("password", ""),
                "is_self": False,
                "enabled": bool(h.get("enabled", True)),
                "online": False,
                "busy": False,
                "helper_reports_busy": False,
                "current_job_id": None,
                "current_frame": None,
                "stop_after_frame": False,
                "force_stopped": False,
                "cancel_cooldown_until": 0.0,
                "offline_strikes": 0,
                "last_log_offset": 0,
                "last_preview_seq": 0,
                "last_assigned_job_id": None,
                "sysinfo": {
                    "cpu_name": "CPU", "cpu_load": 0, "cpu_temp": "N/A",
                    "ram_load": 0, "ram_used": 0, "ram_total": 0,
                    "gpu_name": "GPU", "gpu_load": 0, "gpu_temp": 0,
                    "disk_load": 0, "disk_free": 0, "disk_total": 0,
                },
                "blenders": {},
                "last_seen": 0,
            }
            nodes_order.append(nid)


def save_nodes_config():
    with state_lock:
        self_node = nodes_registry.get("self", {})
        helpers = []
        for nid in nodes_order:
            n = nodes_registry.get(nid)
            if not n or n.get("is_self"):
                continue
            helpers.append({
                "id": n["id"],
                "name": n["name"],
                "address": n["address"],
                "password": n.get("password", ""),
                "enabled": bool(n["enabled"]),
            })
        payload = {
            "self_enabled": bool(self_node.get("enabled", True)),
            "helpers": helpers,
        }
        try:
            tmp_file = NODES_FILE + ".tmp"
            with open(tmp_file, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
            os.replace(tmp_file, NODES_FILE)
        except Exception as e:
            print(f"[Nodes] Failed to save nodes.json: {e}")


def normalize_helper_address(raw_addr):
    addr = (raw_addr or "").strip()
    addr = re.sub(r'^https?://', '', addr, flags=re.IGNORECASE)
    addr = addr.split('/')[0].strip()
    if not addr:
        return ""
    if ':' not in addr:
        addr = f"{addr}:{DEFAULT_HELPER_PORT}"
    return addr


def http_json_request(url, method="GET", payload=None, timeout=3.0, password=None):
    data = None
    headers = {"User-Agent": "WDSRenderMaster/1.0"}
    if password:
        headers["X-WDS-Password"] = str(password)
    if payload is not None:
        data = json.dumps(payload).encode("utf-8")
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8", errors="replace")
        return json.loads(raw) if raw else {}


def http_get_bytes(url, timeout=5.0, password=None):
    headers = {"User-Agent": "WDSRenderMaster/1.0"}
    if password:
        headers["X-WDS-Password"] = str(password)
    req = urllib.request.Request(url, headers=headers, method="GET")
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def get_drives():
    drives = []
    if platform.system() == "Windows":
        import ctypes
        bitmask = ctypes.windll.kernel32.GetLogicalDrives()
        for letter in string.ascii_uppercase:
            if bitmask & 1:
                drives.append({"name": f"Local Disk ({letter}:)", "path": f"{letter}:\\", "is_dir": True})
            bitmask >>= 1
    else:
        drives = [{"name": "Root (/)", "path": "/", "is_dir": True}]
    return drives


def analyze_blend(filepath, blender_cmd=None, scene_name="Default"):
    cmd_exe = blender_cmd or DEFAULT_BLENDER_CMD
    try:
        res = subprocess.run(
            [cmd_exe, "-b", filepath, "--python-exit-code", "1", "-P", ANALYZE_SCRIPT, "--", str(scene_name)],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8", errors="replace",
            **_subprocess_no_window_kwargs(),
        )
        match = re.search(r'---ANALYZE_START---\n(.*?)\n---ANALYZE_END---', res.stdout, re.DOTALL)
        if match:
            return json.loads(match.group(1))
        tail_out = "\n".join((res.stdout or "").splitlines()[-20:])
        tail_err = "\n".join((res.stderr or "").splitlines()[-10:])
        print(f"[Analyze Failed] rc={res.returncode}\nSTDOUT:\n{tail_out}\nSTDERR:\n{tail_err}")
    except Exception as e:
        print(f"Analysis error: {e}")
    return None


def get_or_create_node_state(job, node_id):
    node = nodes_registry.get(node_id)
    node_name = node["name"] if node else (job.get("node_states", {}).get(node_id, {}).get("node_name") or node_id)
    node_states = job.setdefault("node_states", {})
    if node_id not in node_states:
        node_states[node_id] = {
            "node_id": node_id,
            "node_name": node_name,
            "status": "idle",
            "live_stats": make_default_live_stats(0),
            "crashes": 0,
            "crashes_without_progress": 0,
            "frames_since_reset": 0,
            "logs": "",
            "log_base_offset": 0,
            "frame_times": [],
            "has_preview": False,
            "preview_ts": 0,
        }
    else:
        node_states[node_id]["node_name"] = node_name
        node_states[node_id].setdefault("log_base_offset", 0)
    return node_states[node_id]


def get_job_allowed_node_ids(job):
    settings = job.get("settings", {})
    explicit = settings.get("nodes")
    is_anim = settings.get("is_animation", True)
    with state_lock:
        enabled_ids = [nid for nid in nodes_order if nid in nodes_registry and nodes_registry[nid]["enabled"]]
        if explicit is None or explicit == "auto":
            if is_anim:
                return enabled_ids
            if "self" in enabled_ids:
                return ["self"]
            return enabled_ids[:1]
        return [nid for nid in explicit if nid in enabled_ids]


def create_job(filepath, filename, analyze=True, extract_root=None, from_local=False, source_zip=None, folders=None):
    job_id = str(int(time.time() * 1000))
    analyzed_data = analyze_blend(filepath) if analyze else None
    was_analyzed = bool(analyzed_data)
    if analyzed_data:
        settings = analyzed_data
    else:
        settings = {
            "scenes": [],
            "active_scene": "Default",
            "scene_cameras": {},
            "scene_active_cameras": {},
            "active_camera": "Default",
            "start_frame": "Default",
            "end_frame": "Default",
            "renderer": "Default",
            "samples": "Default",
            "res_x": "Default",
            "res_y": "Default",
        }

    job = {
        "id": job_id,
        "name": filename,
        "filepath": filepath,
        "extract_root": extract_root,
        "from_local": from_local,
        "source_zip": source_zip,
        "package_zip": None,
        "blend_relpath": os.path.basename(filepath),
        "status": "idle",
        "prepared": False,
        "settings": {
            "scene": settings["active_scene"],
            "camera": settings.get("active_camera", "Default"),
            "available_scenes": settings.get("scenes", []),
            "scene_cameras": settings.get("scene_cameras", {}),
            "scene_active_cameras": settings.get("scene_active_cameras", {}),
            "analyzed": was_analyzed,
            "renderer": settings["renderer"],
            "start_frame": settings["start_frame"],
            "end_frame": settings["end_frame"],
            "original_start_frame": settings["start_frame"],
            "samples": settings["samples"],
            "res_x": settings.get("res_x", "Default"),
            "res_y": settings.get("res_y", "Default"),
            "device": "GPU",
            "gpu_engine": "OPTIX",
            "timeout_min": 20,
            "is_animation": True,
            "redirect_fon": True,
            "restart_per_frame": False,
            "nodes": None,  # None => auto (all enabled for anim, self for single frame)
        },
        "progress": 0,
        "logs": "",
        "frame_times": [],
        "frames": {},
        "node_states": {},
        "excluded_nodes": [],
        "folders": [str(fid) for fid in dict.fromkeys(folders or []) if fid],
        "has_preview": False,
        "has_video": False,
        "render_started_at": None,
        "render_finished_at": None,
        "elapsed_render_sec": 0.0,
        "estimated_remaining_sec": None,
        "active_node_count": 0,
        "live_stats": make_default_live_stats(0),
    }
    with state_lock:
        queue_jobs[job_id] = job
        queue_order.append(job_id)
    save_queue_cache()
    return job


def extract_and_find_blend(zip_path, extract_to):
    os.makedirs(extract_to, exist_ok=True)
    with zipfile.ZipFile(zip_path, 'r') as zip_ref:
        zip_ref.extractall(extract_to)
    for root, _, files in os.walk(extract_to):
        for file in files:
            if file.lower().endswith('.blend'):
                return os.path.join(root, file)
    return None


def create_project_package(job):
    """Package the .blend (and project assets if from zip or safe local project folder) for helper downloads."""
    job_id = job["id"]
    task_id = f"pkg_{job_id}"
    pkg_path = os.path.join(WORK_DIR, "packages", f"{job_id}.zip")
    if os.path.exists(pkg_path) and os.path.getsize(pkg_path) > 0:
        job["package_zip"] = pkg_path
        return pkg_path

    tmp_path = pkg_path + ".tmp"
    extract_root = job.get("extract_root")
    filepath = job["filepath"]
    source_zip = job.get("source_zip")

    try:
        if source_zip and os.path.exists(source_zip):
            upsert_task(task_id, job_id, "package", "Packaging Project", progress=None, detail="Copying source archive...")
            if extract_root and os.path.isdir(extract_root):
                job["blend_relpath"] = os.path.relpath(filepath, extract_root).replace("\\", "/")
            shutil.copy2(source_zip, tmp_path)
            os.replace(tmp_path, pkg_path)
            job["package_zip"] = pkg_path
            upsert_task(task_id, job_id, "package", "Packaging Project", progress=100, detail="Package ready", status="done")
            return pkg_path

        entries = []
        if extract_root and os.path.isdir(extract_root):
            job["blend_relpath"] = os.path.relpath(filepath, extract_root).replace("\\", "/")
            for root, _, files in os.walk(extract_root):
                for fn in files:
                    full = os.path.join(root, fn)
                    arc = os.path.relpath(full, extract_root)
                    entries.append((full, arc))
        else:
            blend_name = os.path.basename(filepath)
            job["blend_relpath"] = blend_name
            entries.append((filepath, blend_name))

            if job.get("from_local"):
                blend_dir = os.path.dirname(filepath)
                p = Path(blend_dir)
                unsafe_names = {"desktop", "downloads", "documents", "users", "windows", "program files", "program files (x86)"}
                if len(p.parts) > 2 and p.name.lower() not in unsafe_names:
                    asset_folders = {"textures", "tex", "assets", "maps", "images", "hdr", "hdri", "sound", "audio", "fonts", "cache", "caches", "sim"}
                    total_bytes = os.path.getsize(filepath)
                    for entry in os.scandir(blend_dir):
                        if entry.is_dir() and entry.name.lower() in asset_folders:
                            for root, _, files in os.walk(entry.path):
                                for fn in files:
                                    if fn.lower().endswith(('.blend1', '.blend2', '.mp4', '.tmp')):
                                        continue
                                    full = os.path.join(root, fn)
                                    try:
                                        sz = os.path.getsize(full)
                                    except OSError:
                                        continue
                                    if total_bytes + sz > MAX_PACKAGE_BYTES:
                                        continue
                                    total_bytes += sz
                                    arc = os.path.relpath(full, blend_dir)
                                    entries.append((full, arc))

        total_files = max(1, len(entries))
        upsert_task(task_id, job_id, "package", "Packaging Project", progress=0, detail=f"0 / {total_files} files")
        with zipfile.ZipFile(tmp_path, "w", zipfile.ZIP_STORED) as zf:
            for idx, (full, arc) in enumerate(entries, 1):
                zf.write(full, arc)
                pct = int((idx / total_files) * 100)
                upsert_task(task_id, job_id, "package", "Packaging Project", progress=pct, detail=f"Packing {idx} / {total_files} files")

        os.replace(tmp_path, pkg_path)
        job["package_zip"] = pkg_path
        upsert_task(task_id, job_id, "package", "Packaging Project", progress=100, detail=f"Ready ({total_files} files)", status="done")
        return pkg_path
    except Exception as e:
        upsert_task(task_id, job_id, "package", "Packaging Project", progress=0, detail=str(e), status="error", error=str(e))
        raise


def parse_time_to_seconds(time_str):
    parts = time_str.split(':')
    if len(parts) == 2:
        return float(parts[0]) * 60 + float(parts[1])
    elif len(parts) == 3:
        return float(parts[0]) * 3600 + float(parts[1]) * 60 + float(parts[2])
    return 0.0


def format_duration_hms(seconds):
    if seconds is None:
        return "--:--"
    sec = max(0, int(round(seconds)))
    h = sec // 3600
    m = (sec % 3600) // 60
    s = sec % 60
    if h > 0:
        return f"{h:02d}:{m:02d}:{s:02d}"
    return f"{m:02d}:{s:02d}"


def login_required(f):
    @wraps(f)
    def decorated_function(*args, **kwargs):
        if not session.get('logged_in'):
            return jsonify({"error": "Unauthorized"}), 401
        return f(*args, **kwargs)
    return decorated_function


def upsert_task(task_id, job_id, task_type, label, progress=0, detail="", status="running", error=None, download_url=None):
    now_ts = time.time()
    with state_lock:
        existing = active_tasks.get(task_id, {})
        finished_at = existing.get("finished_at")
        if status in ("done", "error"):
            if not finished_at:
                finished_at = now_ts
        else:
            finished_at = None

        active_tasks[task_id] = {
            "id": task_id,
            "job_id": job_id,
            "type": task_type,
            "label": label,
            "detail": detail,
            "progress": None if progress is None else max(0, min(100, int(progress))),
            "status": status,
            "error": error,
            "download_url": download_url,
            "updated_at": now_ts,
            "finished_at": finished_at,
        }


def get_active_tasks_snapshot(job_id=None):
    now_ts = time.time()
    out = []
    with state_lock:
        stale_ids = [
            tid for tid, t in active_tasks.items()
            if t.get("status") in ("done", "error") and t.get("finished_at") and (now_ts - t["finished_at"]) > 15.0
        ]
        for tid in stale_ids:
            del active_tasks[tid]

        for t in active_tasks.values():
            if job_id is None or t.get("job_id") == job_id:
                out.append(copy.deepcopy(t))
    out.sort(key=lambda x: x.get("updated_at", 0), reverse=True)
    return out


def append_job_log(job_id, message):
    with state_lock:
        if job_id in queue_jobs:
            queue_jobs[job_id]["logs"] += message
            if len(queue_jobs[job_id]["logs"]) > 60000:
                queue_jobs[job_id]["logs"] = queue_jobs[job_id]["logs"][-60000:]


def append_node_log(job_id, node_id, message):
    with state_lock:
        job = queue_jobs.get(job_id)
        if not job:
            return
        ns = get_or_create_node_state(job, node_id)
        ns["logs"] += message
        if len(ns["logs"]) > 50000:
            trim = len(ns["logs"]) - 50000
            ns["log_base_offset"] = ns.get("log_base_offset", 0) + trim
            ns["logs"] = ns["logs"][-50000:]


def parse_blender_line(line, live_stats):
    """Parse Blender stdout into live_stats dict; returns (frame_int_or_None, time_sec_or_None, saved_bool)."""
    frame_val = None
    time_sec = None
    saved = False

    m_frame = re.search(r'(?:Fra|Frame)[:\s]*(\d+)', line)
    if m_frame:
        frame_val = int(m_frame.group(1))
        live_stats['frame'] = frame_val

    m_time = re.search(r'Time[:\s]*([\d:\.]+)', line)
    if m_time:
        live_stats['time'] = m_time.group(1)
        try:
            time_sec = parse_time_to_seconds(m_time.group(1))
        except Exception:
            pass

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

    if "Saved:" in line or "Video append frame" in line:
        saved = True

    return frame_val, time_sec, saved


# --- DISCORD PUBLISHING HELPERS ---
def _run_ffmpeg_with_progress(cmd, cwd, total_frames, on_progress=None):
    proc = subprocess.Popen(
        cmd,
        cwd=cwd,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        bufsize=1,
        **_subprocess_no_window_kwargs(),
    )
    tail_lines = []
    total_f = max(1, int(total_frames or 1))
    total_us = (total_f / 24.0) * 1_000_000.0

    for raw_line in iter(proc.stdout.readline, ""):
        ln = raw_line.strip()
        if not ln:
            continue
        if ln.startswith("frame="):
            try:
                cur_f = int(ln.split("=", 1)[1].strip())
                pct = min(99, max(0, int((cur_f / total_f) * 100)))
                if on_progress:
                    on_progress(pct, min(cur_f, total_f), total_f)
            except Exception:
                pass
        elif ln.startswith("out_time_us="):
            try:
                us = int(ln.split("=", 1)[1].strip())
                pct = min(99, max(0, int((us / max(1.0, total_us)) * 100)))
                est_f = min(total_f, max(0, int((pct / 100.0) * total_f)))
                if on_progress:
                    on_progress(pct, est_f, total_f)
            except Exception:
                pass
        elif "=" not in ln:
            tail_lines.append(ln)
            if len(tail_lines) > 25:
                tail_lines.pop(0)

    proc.wait()
    if proc.returncode != 0:
        raise RuntimeError("\n".join(tail_lines) or f"FFmpeg exited with code {proc.returncode}")


def create_discord_mp4(job_id, files, preview_dir, progress_cb=None):
    if not FFMPEG_AVAILABLE or not files:
        return None

    ffmpeg_exe = imageio_ffmpeg.get_ffmpeg_exe()
    concat_file = os.path.join(preview_dir, f"{job_id}_discord_concat.txt")
    discord_mp4 = os.path.join(preview_dir, f"{job_id}_discord.mp4")

    if os.path.exists(discord_mp4):
        try:
            os.remove(discord_mp4)
        except OSError:
            pass

    fps = 24.0
    total_frames = len(files)
    duration_sec = max(total_frames / fps, 0.5)
    initial_kbps = int((8_800_000 * 8) / duration_sec / 1000)
    initial_kbps = max(120, min(initial_kbps, 8000))

    with open(concat_file, "w", encoding="utf-8") as f:
        for file in files:
            f.write(f"file '{os.path.basename(file)}'\n")
            f.write(f"duration {1.0 / fps}\n")
        f.write(f"file '{os.path.basename(files[-1])}'\n")

    attempts = [
        {"vf": "pad=ceil(iw/2)*2:ceil(ih/2)*2", "kbps": initial_kbps, "use_crf": True},
        {"vf": "scale=-2:'min(720,ih)',pad=ceil(iw/2)*2:ceil(ih/2)*2", "kbps": max(100, int(initial_kbps * 0.70)), "use_crf": False},
        {"vf": "scale=-2:'min(480,ih)',pad=ceil(iw/2)*2:ceil(ih/2)*2", "kbps": max(80, int(initial_kbps * 0.48)), "use_crf": False},
        {"vf": "scale=-2:'min(360,ih)',pad=ceil(iw/2)*2:ceil(ih/2)*2", "kbps": max(60, int(initial_kbps * 0.30)), "use_crf": False},
    ]

    try:
        for idx, attempt in enumerate(attempts, 1):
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
                "-progress", "pipe:1",
                "-nostats",
                discord_mp4,
            ])

            def _cb(pct, cur_f, tot_f, pass_num=idx):
                if progress_cb:
                    progress_cb(pct, pass_num, len(attempts), cur_f, tot_f)

            _run_ffmpeg_with_progress(cmd, preview_dir, total_frames, on_progress=_cb)

            if os.path.exists(discord_mp4) and os.path.getsize(discord_mp4) <= DISCORD_MAX_BYTES:
                return discord_mp4

        if os.path.exists(discord_mp4) and os.path.getsize(discord_mp4) <= DISCORD_MAX_BYTES:
            return discord_mp4
        return None
    finally:
        if os.path.exists(concat_file):
            try:
                os.remove(concat_file)
            except OSError:
                pass


def compress_image_for_discord(job_id, image_path, preview_dir):
    if os.path.getsize(image_path) <= DISCORD_MAX_BYTES:
        return image_path

    if not FFMPEG_AVAILABLE:
        return image_path

    ffmpeg_exe = imageio_ffmpeg.get_ffmpeg_exe()
    discord_jpg = os.path.join(preview_dir, f"{job_id}_discord.jpg")

    for qscale in ("2", "5", "8", "12"):
        try:
            subprocess.run([
                ffmpeg_exe, "-y",
                "-i", image_path,
                "-q:v", qscale,
                discord_jpg,
            ], check=True, capture_output=True, text=True)
            if os.path.exists(discord_jpg) and os.path.getsize(discord_jpg) <= DISCORD_MAX_BYTES:
                return discord_jpg
        except Exception:
            break

    return image_path


def build_discord_embed(job_snapshot, attachment_filename=None, is_image=False, file_size_bytes=None):
    job_id = job_snapshot["id"]
    job_name = job_snapshot["name"]
    s = job_snapshot.get("settings", {})

    orig_start = s.get("original_start_frame", s.get("start_frame", "Default"))
    end_frame = s.get("end_frame", "Default")
    is_anim = s.get("is_animation", True)
    frames_str = f"{orig_start} - {end_frame}" if is_anim else f"Single Frame ({orig_start})"

    res_x = s.get("res_x", "Default")
    res_y = s.get("res_y", "Default")
    res_str = f"{res_x} x {res_y}"

    participating = [ns.get("node_name", nid) for nid, ns in job_snapshot.get("node_states", {}).items() if ns.get("frame_times") or ns.get("crashes")]
    nodes_str = ", ".join(participating) if participating else "Self / DAEPC-2"
    elapsed_str = format_duration_hms(job_snapshot.get("elapsed_render_sec", 0))

    flags = [
        f"Animation: {'Yes' if is_anim else 'No'}",
        f"Restart/Frame: {'Yes' if s.get('restart_per_frame') else 'No'}",
        f"FON Redirect: {'Yes' if s.get('redirect_fon') else 'No'}",
        f"Timeout: {s.get('timeout_min', 20)}m",
        f"Total Time: {elapsed_str}",
    ]

    if file_size_bytes is not None:
        size_mb = file_size_bytes / (1024 * 1024)
        flags.append(f"Upload Size: {size_mb:.2f} MB")

    embed = {
        "title": f"Render Finished: {job_name}"[:256],
        "color": 0x57F287,
        "fields": [
            {"name": "Job Code", "value": f"`{job_id}`", "inline": True},
            {"name": "Filename", "value": f"`{job_name}`", "inline": True},
            {"name": "Blender", "value": str(server_settings.get("blender_name", DEFAULT_BLENDER_NAME)), "inline": True},
            {"name": "Renderer", "value": str(s.get("renderer", "Default")), "inline": True},
            {"name": "Device", "value": str(s.get("device", "GPU")), "inline": True},
            {"name": "Scene", "value": str(s.get("scene", "Default")), "inline": True},
            {"name": "Resolution", "value": res_str, "inline": True},
            {"name": "Samples", "value": str(s.get("samples", "Default")), "inline": True},
            {"name": "Frames", "value": frames_str, "inline": True},
            {"name": "Nodes Used", "value": nodes_str, "inline": False},
            {"name": "Pipeline Settings", "value": " | ".join(flags), "inline": False},
        ],
        "footer": {"text": "WDSRender Distributed Farm"},
        "timestamp": datetime.now(timezone.utc).isoformat(),
    }

    if is_image and attachment_filename:
        embed["image"] = {"url": f"attachment://{attachment_filename}"}

    return embed


def post_discord_webhook(payload, file_path=None):
    if not DISCORD_WEBHOOK_URL:
        return

    boundary = f"----BlenderRenderQueue{uuid.uuid4().hex}"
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

    req = urllib.request.Request(DISCORD_WEBHOOK_URL, data=bytes(body), method="POST")
    req.add_header("Content-Type", f"multipart/form-data; boundary={boundary}")
    req.add_header("User-Agent", "BlenderRenderQueue/1.0")

    try:
        with urllib.request.urlopen(req, timeout=120) as resp:
            return resp.status
    except urllib.error.HTTPError as e:
        err_body = e.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"Discord HTTP {e.code}: {err_body}")


loaded_plugins = {}  # filename -> {"module", "info", "enabled", "params": {key: val}}

def load_plugins_from_dir():
    global loaded_plugins
    os.makedirs(PLUGINS_DIR, exist_ok=True)
    saved_cfg = {}
    if os.path.exists(PLUGINS_CFG_FILE):
        try:
            with open(PLUGINS_CFG_FILE, "r", encoding="utf-8") as f:
                saved_cfg = json.load(f)
        except Exception:
            pass

    new_plugins = {}
    for fname in sorted(os.listdir(PLUGINS_DIR)):
        if not fname.endswith(".py") or fname.startswith("_"):
            continue
        fpath = os.path.join(PLUGINS_DIR, fname)
        try:
            spec = importlib.util.spec_from_file_location(f"wds_plugin_{fname[:-3]}", fpath)
            mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod)
            info = getattr(mod, "PLUGIN_INFO", None)
            if info is None:
                info = getattr(mod, "ADDON_INFO", {})
            if not isinstance(info, dict):
                info = {}
            sc = saved_cfg.get(fname, {})
            params_vals = {}
            for p in info.get("params", []):
                pk = p.get("key")
                if pk:
                    params_vals[pk] = sc.get("params", {}).get(pk, p.get("default", ""))
            new_plugins[fname] = {
                "module": mod,
                "info": info,
                "enabled": bool(sc.get("enabled", False)),
                "params": params_vals,
            }
        except Exception as e:
            print(f"[Plugins] Failed loading {fname}: {e}")
    loaded_plugins = new_plugins
    return loaded_plugins


def save_plugins_config():
    os.makedirs(PLUGINS_DIR, exist_ok=True)
    out = {}
    for fname, data in loaded_plugins.items():
        out[fname] = {"enabled": bool(data["enabled"]), "params": dict(data["params"])}
    try:
        with open(PLUGINS_CFG_FILE, "w", encoding="utf-8") as f:
            json.dump(out, f, indent=2)
    except Exception as e:
        print(f"[Plugins] Failed saving config: {e}")


def run_plugins_hook(hook_name, job_snapshot):
    preview_dir = os.path.join(WORK_DIR, "previews")
    ctx = {"work_dir": WORK_DIR, "preview_dir": preview_dir, "server_settings": copy.deepcopy(server_settings)}
    for fname, data in list(loaded_plugins.items()):
        if not data.get("enabled"):
            continue
        fn = getattr(data["module"], hook_name, None)
        if callable(fn):
            try:
                fn(job_snapshot, dict(data["params"]), ctx)
            except Exception as e:
                print(f"[Plugins] {fname}.{hook_name} error: {e}")


def _unused_publish_job_to_discord_legacy(job_snapshot):
    if not server_settings.get("discord_enabled", True) or not DISCORD_WEBHOOK_URL:
        return
    job_id = job_snapshot["id"]
    task_id = f"discord_{job_id}"
    preview_dir = os.path.join(WORK_DIR, "previews")

    try:
        frame_files = sorted(glob.glob(os.path.join(preview_dir, f"{job_id}_[0-9]*.png")))
        is_anim_setting = job_snapshot.get("settings", {}).get("is_animation", True)
        is_single_image = (not is_anim_setting) or (len(frame_files) <= 1)

        upload_path = None
        is_image_upload = False

        if is_single_image:
            upsert_task(task_id, job_id, "discord", "Publishing to Discord", progress=30, detail="Preparing image...")
            candidate = frame_files[-1] if frame_files else None
            if not candidate:
                for fallback_name in (f"{job_id}_.png", f"{job_id}.png"):
                    fallback_path = os.path.join(preview_dir, fallback_name)
                    if os.path.exists(fallback_path):
                        candidate = fallback_path
                        break

            if candidate and os.path.exists(candidate):
                append_job_log(job_id, "\n[Discord] Preparing single image for webhook...\n")
                upload_path = compress_image_for_discord(job_id, candidate, preview_dir)
                is_image_upload = True
            else:
                append_job_log(job_id, "\n[Discord] No output image found; sending embed only.\n")
        else:
            if not FFMPEG_AVAILABLE:
                upsert_task(task_id, job_id, "discord", "Publishing to Discord", progress=40, detail="Preparing preview image...")
                append_job_log(job_id, "\n[Discord] imageio-ffmpeg unavailable; posting preview image & embed instead of MP4.\n")
                fallback_preview = os.path.join(preview_dir, f"{job_id}.png")
                if os.path.exists(fallback_preview):
                    upload_path = compress_image_for_discord(job_id, fallback_preview, preview_dir)
                    is_image_upload = True
            else:
                append_job_log(job_id, "\n[Discord] Rendering separate Discord MP4 (max 10 MB)...\n")
                upsert_task(task_id, job_id, "discord", "Discord MP4", progress=0, detail=f"0 / {len(frame_files)} frames")

                def _discord_prog(pct, pass_num, total_passes, cur_f, tot_f):
                    scaled = min(90, int(pct * 0.90))
                    upsert_task(
                        task_id, job_id, "discord", "Discord MP4",
                        progress=scaled,
                        detail=f"Pass {pass_num}/{total_passes}: Frame {cur_f} / {tot_f}",
                    )

                upload_path = create_discord_mp4(job_id, frame_files, preview_dir, progress_cb=_discord_prog)
                if not upload_path:
                    append_job_log(job_id, "[Discord] Could not compress MP4 under 10 MB; posting preview image instead.\n")
                    fallback_preview = os.path.join(preview_dir, f"{job_id}.png")
                    if os.path.exists(fallback_preview):
                        upload_path = compress_image_for_discord(job_id, fallback_preview, preview_dir)
                        is_image_upload = True

        file_size = os.path.getsize(upload_path) if (upload_path and os.path.exists(upload_path)) else None
        attach_name = os.path.basename(upload_path) if upload_path else None
        upsert_task(task_id, job_id, "discord", "Publishing to Discord", progress=95, detail=f"Uploading {attach_name or 'embed'}...")
        embed = build_discord_embed(
            job_snapshot,
            attachment_filename=attach_name,
            is_image=is_image_upload,
            file_size_bytes=file_size,
        )

        post_discord_webhook({"embeds": [embed]}, file_path=upload_path)
        upsert_task(task_id, job_id, "discord", "Published to Discord", progress=100, detail=attach_name or "Embed sent", status="done")
        append_job_log(job_id, f"[Discord] Published successfully ({attach_name or 'embed only'}).\n")
    except Exception as e:
        upsert_task(task_id, job_id, "discord", "Discord Publish", progress=0, detail=str(e), status="error", error=str(e))
        append_job_log(job_id, f"\n[Discord] Publish error: {e}\n")


# --- BLENDER SCRIPT BUILDERS (SELF NODE) ---
def build_blender_overrides_code(job, fon_dir):
    s = job["settings"]
    scene_val = json.dumps(str(s.get("scene", "Default")))
    camera_val = json.dumps(str(s.get("camera", "Default")))
    renderer_val = json.dumps(str(s.get("renderer", "Default")))
    res_x_val = json.dumps(str(s.get("res_x", "Default")))
    res_y_val = json.dumps(str(s.get("res_y", "Default")))
    device_val = json.dumps(str(s.get("device", "GPU")))
    gpu_engine_val = json.dumps(str(s.get("gpu_engine", "OPTIX")).upper())
    samples_val = json.dumps(str(s.get("samples", "Default")))
    redirect_fon = bool(s.get("redirect_fon", True))
    fon_dir_val = json.dumps(fon_dir)

    code = f"""import bpy, os, glob, shutil, time, json, sys, socket

target_scene = {scene_val}
if target_scene != 'Default' and target_scene in bpy.data.scenes:
    scene = bpy.data.scenes[target_scene]
    try:
        for wm in bpy.data.window_managers:
            for win in wm.windows:
                win.scene = scene
    except Exception:
        pass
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


def write_self_oneshot_script(job, frame, preview_dir, fon_dir):
    job_id = job["id"]
    script_path = os.path.join(WORK_DIR, "scripts", f"self_oneshot_{job_id}.py")
    base_code = build_blender_overrides_code(job, fon_dir)
    job_preview = os.path.join(preview_dir, f"{job_id}.png")
    node_preview = os.path.join(preview_dir, f"{job_id}_node_self.png")
    out_prefix = os.path.join(preview_dir, f"{job_id}_")

    extra = f"""
scene.render.filepath = {json.dumps(out_prefix)}

def copy_preview(sc, depsgraph):
    pattern = os.path.join({json.dumps(preview_dir)}, f"{job_id}_[0-9]*.png")
    files = glob.glob(pattern)
    if files:
        latest_file = max(files, key=os.path.getmtime)
        for target in ({json.dumps(job_preview)}, {json.dumps(node_preview)}):
            for _ in range(4):
                try:
                    tmp_t = target + ".tmp"
                    shutil.copy2(latest_file, tmp_t)
                    os.replace(tmp_t, target)
                    break
                except Exception:
                    time.sleep(0.15)
        print("---PREVIEW_SAVED---", flush=True)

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


def write_self_persistent_script(job, preview_dir, fon_dir):
    job_id = job["id"]
    script_path = os.path.join(WORK_DIR, "scripts", f"self_persist_{job_id}.py")
    base_code = build_blender_overrides_code(job, fon_dir)
    job_preview = os.path.join(preview_dir, f"{job_id}.png")
    node_preview = os.path.join(preview_dir, f"{job_id}_node_self.png")
    out_prefix = os.path.join(preview_dir, f"{job_id}_")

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
                bpy.ops.render.render(animation=True, scene=scene.name)
                expected = os.path.join({json.dumps(preview_dir)}, f"{job_id}_{{frame:04d}}.png")
                if not os.path.exists(expected):
                    matches = glob.glob(os.path.join({json.dumps(preview_dir)}, f"{job_id}_*{{frame}}.png"))
                    expected = matches[0] if matches else expected
            else:
                expected = os.path.join({json.dumps(preview_dir)}, f"{job_id}_{{frame:04d}}.png")
                scene.render.filepath = os.path.join({json.dumps(preview_dir)}, f"{job_id}_{{frame:04d}}")
                bpy.ops.render.render(write_still=True, scene=scene.name)

            if os.path.exists(expected):
                for target in ({json.dumps(job_preview)}, {json.dumps(node_preview)}):
                    for _ in range(4):
                        try:
                            tmp_t = target + ".tmp"
                            shutil.copy2(expected, tmp_t)
                            os.replace(tmp_t, target)
                            break
                        except Exception:
                            time.sleep(0.15)
                print("---PREVIEW_SAVED---", flush=True)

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


def close_self_persistent_session(force=False):
    global self_persistent_session
    sess = self_persistent_session
    self_persistent_session = None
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


def abort_node_current_frame(nid, target_job_id=None, new_status="disabled"):
    """Immediately stop whatever frame a node is currently rendering and return it to waiting."""
    global self_active_process
    helper_cancel = None
    with state_lock:
        node = nodes_registry.get(nid)
        if not node:
            return
        is_active = bool(node.get("busy") or node.get("helper_reports_busy"))
        jid = node.get("current_job_id")
        if not is_active and not jid:
            return
        if target_job_id is not None and jid is not None and jid != target_job_id:
            return
        cur_f = node.get("current_frame")

        if jid and jid in queue_jobs:
            job = queue_jobs[jid]
            if cur_f is not None and str(cur_f) in job["frames"]:
                fr = job["frames"][str(cur_f)]
                if fr["status"] == "rendering" and fr.get("node_id") == nid:
                    fr["status"] = "waiting"
                    fr["node_id"] = None
                    fr["node_name"] = None
                    fr["started_at"] = None
            ns = get_or_create_node_state(job, nid)
            ns["status"] = new_status
            ns["logs"] += f"\n[!] Node stopped mid-frame (frame {cur_f} returned to queue).\n"
            update_job_progress_metrics(job)

        if node.get("is_self"):
            node["force_stopped"] = True
            if self_active_process and self_active_process.poll() is None:
                try:
                    self_active_process.terminate()
                except Exception:
                    pass
            close_self_persistent_session(force=True)
        elif node.get("online"):
            helper_cancel = (node["address"], jid or target_job_id, node.get("password", ""))
            node["helper_reports_busy"] = True
            node["cancel_cooldown_until"] = time.time() + 4.5

        node["busy"] = False
        node["current_job_id"] = None
        node["current_frame"] = None
        node["stop_after_frame"] = False

    if helper_cancel:
        def _cancel_h(addr, j, pw):
            try:
                http_json_request(f"http://{addr}/api/node/cancel", method="POST", payload={"job_id": j}, timeout=5.0, password=pw)
            except Exception:
                pass
        threading.Thread(target=_cancel_h, args=helper_cancel, daemon=True).start()
    render_worker_wakeup.set()

# --- FRAME ACCOUNTING & COMPLETION ---
def record_node_crash(job_id, node_id, frame, reason="Render crash or timeout"):
    with state_lock:
        job = queue_jobs.get(job_id)
        if not job:
            return
        ns = get_or_create_node_state(job, node_id)
        ns["crashes"] += 1
        ns["crashes_without_progress"] += 1
        ns["live_stats"]["crashes"] = ns["crashes"]
        ns["logs"] += f"\n[!] Crash/Restart #{ns['crashes']} on frame {frame}: {reason}\n"

        f_key = str(frame)
        if f_key in job["frames"] and job["frames"][f_key]["status"] != "done":
            job["frames"][f_key]["status"] = "waiting"
            job["frames"][f_key]["node_id"] = None
            job["frames"][f_key]["node_name"] = None
            job["frames"][f_key]["started_at"] = None

        if ns["crashes_without_progress"] > 5:
            if node_id not in job["excluded_nodes"]:
                job["excluded_nodes"].append(node_id)
            ns["status"] = "excluded"
            msg = f"\n[!] CRITICAL: Node '{ns['node_name']}' exceeded 5 crashes without completing 2 frames. Excluded from this project.\n"
            ns["logs"] += msg
            job["logs"] += msg

        if node_id in nodes_registry:
            nodes_registry[node_id]["busy"] = False
            nodes_registry[node_id]["current_job_id"] = None
            nodes_registry[node_id]["current_frame"] = None

    save_queue_cache()
    render_worker_wakeup.set()


def record_frame_completed(job_id, node_id, frame, render_time_sec=None):
    should_finalize = False
    with state_lock:
        job = queue_jobs.get(job_id)
        if not job:
            return False
        ns = get_or_create_node_state(job, node_id)
        node_name = ns["node_name"]
        res_str = f"{job['settings'].get('res_x', 'Default')}x{job['settings'].get('res_y', 'Default')}"

        f_key = str(frame)
        now_ts = time.time()
        f_entry = job["frames"].get(f_key)
        if f_entry:
            if render_time_sec is None and f_entry.get("started_at"):
                render_time_sec = max(0.1, now_ts - f_entry["started_at"])
            f_entry["status"] = "done"
            f_entry["node_id"] = node_id
            f_entry["node_name"] = node_name
            f_entry["render_time"] = round(float(render_time_sec or 0.0), 2)
            f_entry["resolution"] = res_str
            f_entry["finished_at"] = now_ts

        if render_time_sec is not None:
            rt = round(float(render_time_sec), 2)
            existing_job = next((ft for ft in job["frame_times"] if ft["frame"] == frame), None)
            if existing_job:
                existing_job["time"] = rt
            else:
                job["frame_times"].append({"frame": frame, "time": rt})
                job["frame_times"].sort(key=lambda x: x["frame"])

            existing_node = next((ft for ft in ns["frame_times"] if ft["frame"] == frame), None)
            if existing_node:
                existing_node["time"] = rt
            else:
                ns["frame_times"].append({"frame": frame, "time": rt})
                ns["frame_times"].sort(key=lambda x: x["frame"])

            if ns["live_stats"].get("time") in (None, "--:--.--"):
                mins = int(rt // 60)
                secs = rt - (mins * 60)
                ns["live_stats"]["time"] = f"{mins:02d}:{secs:05.2f}"

        ns["frames_since_reset"] += 1
        if ns["frames_since_reset"] >= 2:
            ns["crashes_without_progress"] = 0
            ns["frames_since_reset"] = 0

        preview_dir = os.path.join(WORK_DIR, "previews")
        safe_jid = secure_filename(str(job_id))
        safe_nid = secure_filename(str(node_id))
        node_prev_path = os.path.join(preview_dir, f"{safe_jid}_node_{safe_nid}.png")
        job_prev_path = os.path.join(preview_dir, f"{safe_jid}.png")
        frame_png = _find_frame_png_path(job_id, int(frame))
        if frame_png and os.path.exists(frame_png):
            for target in (node_prev_path, job_prev_path):
                try:
                    if (not os.path.exists(target)) or (os.path.getmtime(frame_png) >= os.path.getmtime(target)):
                        tmp_t = target + f".{uuid.uuid4().hex[:6]}.tmp"
                        shutil.copy2(frame_png, tmp_t)
                        os.replace(tmp_t, target)
                except Exception:
                    pass
        ns["has_preview"] = os.path.exists(node_prev_path) or bool(frame_png)
        ns["preview_ts"] = int(now_ts * 1000)
        job["has_preview"] = True

        if node_id in nodes_registry:
            nodes_registry[node_id]["busy"] = False
            nodes_registry[node_id]["current_job_id"] = None
            nodes_registry[node_id]["current_frame"] = None
            if not nodes_registry[node_id]["enabled"]:
                ns["status"] = "disabled"
            elif node_id in job.get("excluded_nodes", []):
                ns["status"] = "excluded"
            elif job["status"] == "paused":
                ns["status"] = "paused"
            else:
                ns["status"] = "idle"

        all_frames = list(job["frames"].values())
        if all_frames and all(fr["status"] == "done" for fr in all_frames):
            should_finalize = True

        update_job_progress_metrics(job)

    if should_finalize:
        finalize_job_done(job_id)
    else:
        save_queue_cache()
    render_worker_wakeup.set()
    return should_finalize


def update_job_progress_metrics(job):
    frames_list = list(job.get("frames", {}).values())
    if not frames_list:
        job["active_node_count"] = 0
        return
    total_count = len(frames_list)
    done_frames = [f for f in frames_list if f["status"] == "done"]
    rendering_frames = [f for f in frames_list if f["status"] == "rendering"]
    done_count = len(done_frames)

    job["active_node_count"] = len(rendering_frames)

    active_fraction = 0.0
    for f in rendering_frames:
        nid = f.get("node_id")
        ns = job.get("node_states", {}).get(nid)
        if not ns:
            continue
        ls = ns.get("live_stats", {})
        cur_s, tot_s = 0, 1
        cur_t, tot_t = 1, 1
        m_s = re.match(r'(\d+)\s*/\s*(\d+)', str(ls.get("sample", "")))
        if m_s:
            cur_s, tot_s = int(m_s.group(1)), max(1, int(m_s.group(2)))
        m_t = re.match(r'(\d+)\s*/\s*(\d+)', str(ls.get("tiles", "")))
        if m_t:
            cur_t, tot_t = int(m_t.group(1)), max(1, int(m_t.group(2)))
        tile_prog = (cur_t - 1) / tot_t
        sample_prog = (cur_s / tot_s) * (1.0 / tot_t)
        active_fraction += min(0.99, max(0.0, tile_prog + sample_prog))

    pct = ((done_count + active_fraction) / max(1, total_count)) * 100.0
    job["progress"] = int(min(100, max(0, pct)))

    lead_ns = None
    for f in rendering_frames:
        ns = job.get("node_states", {}).get(f.get("node_id"))
        if ns:
            lead_ns = ns
            if f.get("node_id") == "self":
                break
    if lead_ns:
        job["live_stats"] = copy.deepcopy(lead_ns["live_stats"])
        total_crashes = sum(ns.get("crashes", 0) for ns in job.get("node_states", {}).values())
        job["live_stats"]["crashes"] = total_crashes

    remaining_frames = total_count - done_count
    if remaining_frames <= 0:
        job["estimated_remaining_sec"] = 0.0
        return

    times = [f["render_time"] for f in done_frames if f.get("render_time")]
    if times:
        avg_frame_sec = sum(times) / len(times)
        active_workers = max(1, len(rendering_frames))
        now_ts = time.time()
        in_flight_credit = sum(min(avg_frame_sec * 0.95, max(0.0, now_ts - (f.get("started_at") or now_ts))) for f in rendering_frames)
        raw_rem = (remaining_frames * avg_frame_sec - in_flight_credit) / active_workers
        job["estimated_remaining_sec"] = max(0.0, raw_rem)
    elif lead_ns and lead_ns["live_stats"].get("remaining") not in (None, "--:--.--"):
        try:
            job["estimated_remaining_sec"] = parse_time_to_seconds(lead_ns["live_stats"]["remaining"])
        except Exception:
            pass


def cleanup_helpers_for_job(job_id):
    with state_lock:
        helpers = [
            copy.deepcopy(n) for n in nodes_registry.values()
            if not n.get("is_self") and n.get("online")
        ]
    for h in helpers:
        def _send_cleanup(addr, jid, pw):
            try:
                http_json_request(f"http://{addr}/api/node/cleanup", method="POST", payload={"job_id": jid}, timeout=4.0, password=pw)
            except Exception:
                pass
        threading.Thread(target=_send_cleanup, args=(h["address"], job_id, h.get("password", "")), daemon=True).start()


def finalize_job_done(job_id):
    global is_rendering, current_render_id
    snapshot = None
    with state_lock:
        job = queue_jobs.get(job_id)
        if not job or job["status"] == "done":
            return
        job["status"] = "done"
        job["progress"] = 100
        job["render_finished_at"] = time.time()
        job["estimated_remaining_sec"] = 0.0
        job["active_node_count"] = 0
        job["logs"] += "\nFinished all frames successfully!\n"
        for ns in job.get("node_states", {}).values():
            if ns["status"] == "rendering":
                ns["status"] = "done"

        remaining_rendering = [
            jid for jid in queue_order
            if jid in queue_jobs and queue_jobs[jid]["status"] == "rendering"
        ]
        remaining_queued = [
            jid for jid in queue_order
            if jid in queue_jobs and queue_jobs[jid]["status"] == "queued"
        ]
        is_rendering = len(remaining_rendering) > 0
        if current_render_id == job_id:
            current_render_id = (remaining_rendering[0] if remaining_rendering else (remaining_queued[0] if remaining_queued else None))
        snapshot = copy.deepcopy(job)

    if self_persistent_session and self_persistent_session.get("job_id") == job_id:
        close_self_persistent_session()

    save_queue_cache()
    if snapshot:
        threading.Thread(target=run_plugins_hook, args=("on_render_done", snapshot), daemon=True).start()


# --- SELF NODE EXECUTION ---
def dispatch_self_frame(job_id, frame):
    global self_active_process, self_persistent_session

    with state_lock:
        job = queue_jobs.get(job_id)
        node = nodes_registry.get("self")
        if not job or not node:
            return
        node["force_stopped"] = False
        job_snap = copy.deepcopy(job)
        ns = get_or_create_node_state(job, "self")
        ns["status"] = "rendering"
        ns["live_stats"]["frame"] = frame

    s = job_snap["settings"]
    global_bname = server_settings.get("blender_name") or DEFAULT_BLENDER_NAME
    _, resolved_cmd, _ = resolve_blender_for_node(AVAILABLE_BLENDERS, global_bname)
    target_blender_cmd = resolved_cmd or DEFAULT_BLENDER_CMD
    preview_dir = os.path.join(WORK_DIR, "previews")
    fon_dir = os.path.join(WORK_DIR, "outputs", job_id)
    if s.get("redirect_fon"):
        os.makedirs(fon_dir, exist_ok=True)

    is_anim = bool(s.get("is_animation", True))
    is_rpf = bool(s.get("restart_per_frame", False))
    use_persistent = is_anim and not is_rpf
    timeout_min = float(s.get("timeout_min", 20))
    settings_sig = json.dumps({
        "blender_cmd": target_blender_cmd,
        "scene": s.get("scene"),
        "camera": s.get("camera"),
        "renderer": s.get("renderer"),
        "res_x": s.get("res_x"),
        "res_y": s.get("res_y"),
        "device": s.get("device"),
        "gpu_engine": s.get("gpu_engine", "OPTIX"),
        "samples": s.get("samples"),
        "redirect_fon": s.get("redirect_fon"),
    }, sort_keys=True)

    start_ts = time.time()
    timed_out = False
    proc = None

    try:
        if use_persistent:
            sess = self_persistent_session
            need_new = (
                not sess
                or sess.get("job_id") != job_id
                or sess.get("settings_sig") != settings_sig
                or not sess.get("proc")
                or sess["proc"].poll() is not None
            )

            if need_new:
                close_self_persistent_session()
                append_node_log(job_id, "self", f"[Self] Launching persistent Blender for job {job_id}...\n")
                script_path = write_self_persistent_script(job_snap, preview_dir, fon_dir)

                srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                srv.bind(("127.0.0.1", 0))
                srv.listen(1)
                srv.settimeout(1.0)
                ipc_port = srv.getsockname()[1]

                cmd = [target_blender_cmd, "-b", job_snap["filepath"], "--log", "render", "--python-exit-code", "1", "-P", script_path, "--",
                       str(ipc_port)]
                proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace", bufsize=1, **_subprocess_no_window_kwargs())
                self_active_process = proc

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
                accept_deadline = time.time() + 120.0
                while time.time() < accept_deadline:
                    while not log_q.empty():
                        ln = log_q.get_nowait()
                        append_node_log(job_id, "self", ln)
                        append_job_log(job_id, ln)
                    with state_lock:
                        cur_j = queue_jobs.get(job_id)
                        stop_now = (
                                nodes_registry.get("self", {}).get("force_stopped")
                                or not nodes_registry.get("self", {}).get("enabled")
                                or not cur_j
                                or cur_j["status"] not in ("rendering", "queued")
                                or "self" in cur_j.get("excluded_nodes", [])
                                or "self" not in get_job_allowed_node_ids(cur_j)
                        )
                    if stop_now:
                        try:
                            proc.terminate()
                        except Exception:
                            pass
                        try:
                            srv.close()
                        except Exception:
                            pass
                        return
                    if proc.poll() is not None:
                        t_read.join(timeout=1.5)
                        while not log_q.empty():
                            ln = log_q.get_nowait()
                            append_node_log(job_id, "self", ln)
                            append_job_log(job_id, ln)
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
                    raise RuntimeError("Persistent Blender IPC handshake timed out")

                ready = False
                deadline = time.time() + 120.0
                buf = ""
                while time.time() < deadline:
                    while not log_q.empty():
                        ln = log_q.get_nowait()
                        append_node_log(job_id, "self", ln)
                        append_job_log(job_id, ln)
                    with state_lock:
                        if nodes_registry.get("self", {}).get("force_stopped") or queue_jobs.get(job_id, {}).get("status") not in ("rendering", "queued"):
                            break
                    if proc.poll() is not None:
                        t_read.join(timeout=1.5)
                        while not log_q.empty():
                            ln = log_q.get_nowait()
                            append_node_log(job_id, "self", ln)
                            append_job_log(job_id, ln)
                        raise RuntimeError(f"Blender exited during startup (Code {proc.returncode})")
                    try:
                        chunk = conn.recv(4096)
                        if not chunk:
                            raise RuntimeError("IPC closed during startup")
                        buf += chunk.decode("utf-8", errors="replace")
                        if "\n" in buf:
                            line_msg, buf = buf.split("\n", 1)
                            evt = json.loads(line_msg)
                            if evt.get("event") == "ready":
                                ready = True
                                break
                    except socket.timeout:
                        continue

                if not ready:
                    with state_lock:
                        cur_j = queue_jobs.get(job_id)
                        was_stopped = nodes_registry.get("self", {}).pop("force_stopped", False) or (cur_j and cur_j["status"] in ("paused", "idle"))
                    if was_stopped:
                        try:
                            proc.terminate()
                        except Exception:
                            pass
                        try:
                            conn.close()
                            srv.close()
                        except Exception:
                            pass
                        return
                    raise RuntimeError("Blender startup timed out waiting for ready signal")

                self_persistent_session = {
                    "job_id": job_id,
                    "settings_sig": settings_sig,
                    "proc": proc,
                    "server_sock": srv,
                    "conn": conn,
                    "log_q": log_q,
                    "ipc_buf": buf,
                }
                sess = self_persistent_session
            else:
                proc = sess["proc"]

            sess["conn"].sendall((json.dumps({"cmd": "render", "frame": frame, "is_animation": True}) + "\n").encode("utf-8"))
            frame_ok = False
            frame_err = None
            frame_done_evt = False
            start_ts = time.time()

            while not frame_done_evt:
                while not sess["log_q"].empty():
                    ln = sess["log_q"].get_nowait()
                    if "---PREVIEW_SAVED---" in ln:
                        with state_lock:
                            if job_id in queue_jobs:
                                queue_jobs[job_id]["has_preview"] = True
                                ns = get_or_create_node_state(queue_jobs[job_id], "self")
                                ns["has_preview"] = True
                                ns["preview_ts"] = int(time.time() * 1000)
                    else:
                        append_node_log(job_id, "self", ln)
                        append_job_log(job_id, ln)
                        with state_lock:
                            if job_id in queue_jobs:
                                ns = get_or_create_node_state(queue_jobs[job_id], "self")
                                parse_blender_line(ln, ns["live_stats"])
                                update_job_progress_metrics(queue_jobs[job_id])

                with state_lock:
                    cur_j = queue_jobs.get(job_id)
                    stop_now = (
                            nodes_registry.get("self", {}).get("force_stopped")
                            or not nodes_registry.get("self", {}).get("enabled")
                            or not cur_j
                            or cur_j["status"] not in ("rendering", "queued")
                            or "self" in cur_j.get("excluded_nodes", [])
                            or "self" not in get_job_allowed_node_ids(cur_j)
                    )
                if stop_now:
                    close_self_persistent_session(force=True)
                    break

                if timeout_min > 0 and (time.time() - start_ts) > (timeout_min * 60):
                    timed_out = True
                    append_node_log(job_id, "self", f"\n[!] Frame {frame} timed out after {timeout_min} min. Terminating...\n")
                    close_self_persistent_session(force=True)
                    break

                if sess["proc"].poll() is not None:
                    frame_err = f"Blender exited with code {sess['proc'].returncode}"
                    close_self_persistent_session()
                    break

                try:
                    chunk = sess["conn"].recv(4096)
                    if not chunk:
                        frame_err = "IPC connection closed unexpectedly"
                        close_self_persistent_session()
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
                            break
                except socket.timeout:
                    continue

            if sess and sess.get("log_q"):
                while not sess["log_q"].empty():
                    ln = sess["log_q"].get_nowait()
                    if "---PREVIEW_SAVED---" not in ln:
                        append_node_log(job_id, "self", ln)
                        append_job_log(job_id, ln)
                        with state_lock:
                            if job_id in queue_jobs:
                                ns = get_or_create_node_state(queue_jobs[job_id], "self")
                                parse_blender_line(ln, ns["live_stats"])

            with state_lock:
                cur_job = queue_jobs.get(job_id)
                job_status = cur_job["status"] if cur_job else "idle"
                was_force_stopped = nodes_registry.get("self", {}).pop("force_stopped", False)

            if (job_status in ("paused", "idle") or was_force_stopped) and not frame_ok:
                with state_lock:
                    if cur_job and str(frame) in cur_job["frames"] and cur_job["frames"][str(frame)]["status"] != "done":
                        cur_job["frames"][str(frame)]["status"] = "waiting"
                        cur_job["frames"][str(frame)]["node_id"] = None
                        cur_job["frames"][str(frame)]["node_name"] = None
                        cur_job["frames"][str(frame)]["started_at"] = None
                    if "self" in nodes_registry and nodes_registry["self"].get("current_job_id") == job_id:
                        nodes_registry["self"]["busy"] = False
                        nodes_registry["self"]["current_job_id"] = None
                        nodes_registry["self"]["current_frame"] = None
                close_self_persistent_session(force=True)
                render_worker_wakeup.set()
                return

            if frame_ok:
                elapsed = time.time() - start_ts
                record_frame_completed(job_id, "self", frame, elapsed)
            else:
                record_node_crash(job_id, "self", frame, frame_err or ("Timeout" if timed_out else "Unknown error"))

            with state_lock:
                self_enabled = nodes_registry["self"]["enabled"]
                cur_status = queue_jobs[job_id]["status"] if job_id in queue_jobs else "idle"
                excluded = "self" in (queue_jobs[job_id]["excluded_nodes"] if job_id in queue_jobs else [])
                allowed = "self" in get_job_allowed_node_ids(queue_jobs[job_id]) if job_id in queue_jobs else False
            if not self_enabled or cur_status not in ("rendering", "queued") or excluded or not allowed:
                close_self_persistent_session()
                with state_lock:
                    if job_id in queue_jobs:
                        ns = get_or_create_node_state(queue_jobs[job_id], "self")
                        if ns["status"] == "rendering":
                            ns["status"] = "disabled" if (not self_enabled or not allowed) else ("excluded" if excluded else "idle")

        else:
            close_self_persistent_session()
            script_path = write_self_oneshot_script(job_snap, frame, preview_dir, fon_dir)
            cmd = [target_blender_cmd, "-b", job_snap["filepath"], "--log", "render", "--python-exit-code", "1"]
            if str(s.get("scene", "Default")) != "Default" and s.get("analyzed"):
                cmd.extend(["-S", str(s["scene"])])
            cmd.extend(["-P", script_path])
            if is_anim or str(s.get("start_frame")) != "Default":
                cmd.extend(["-f", str(frame)])
            else:
                cmd.extend(["--python-expr", "import bpy; bpy.ops.render.render(write_still=True)"])

            proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace", **_subprocess_no_window_kwargs())
            self_active_process = proc

            q = queue.Queue()
            def enqueue_output(out, q_out):
                try:
                    for line in iter(out.readline, ''):
                        q_out.put(line)
                except Exception:
                    pass
                finally:
                    try:
                        out.close()
                    except Exception:
                        pass

            threading.Thread(target=enqueue_output, args=(proc.stdout, q), daemon=True).start()

            while True:
                try:
                    line = q.get(timeout=1.0)
                except queue.Empty:
                    if proc.poll() is not None:
                        break
                    with state_lock:
                        cur_j = queue_jobs.get(job_id)
                        stop_now = (
                                nodes_registry.get("self", {}).get("force_stopped")
                                or not nodes_registry.get("self", {}).get("enabled")
                                or not cur_j
                                or cur_j["status"] not in ("rendering", "queued")
                                or "self" in cur_j.get("excluded_nodes", [])
                                or "self" not in get_job_allowed_node_ids(cur_j)
                        )
                    if stop_now:
                        try:
                            proc.terminate()
                        except Exception:
                            pass
                        break
                    if timeout_min > 0 and (time.time() - start_ts) > (timeout_min * 60):
                        timed_out = True
                        append_node_log(job_id, "self", f"\n[!] CRITICAL: Frame timeout ({timeout_min} min) exceeded. Terminating Blender...\n")
                        try:
                            proc.terminate()
                        except Exception:
                            pass
                        break
                    continue

                if "---PREVIEW_SAVED---" in line:
                    with state_lock:
                        if job_id in queue_jobs:
                            queue_jobs[job_id]["has_preview"] = True
                            ns = get_or_create_node_state(queue_jobs[job_id], "self")
                            ns["has_preview"] = True
                            ns["preview_ts"] = int(time.time() * 1000)
                else:
                    append_node_log(job_id, "self", line)
                    append_job_log(job_id, line)
                    with state_lock:
                        if job_id in queue_jobs:
                            ns = get_or_create_node_state(queue_jobs[job_id], "self")
                            parse_blender_line(line, ns["live_stats"])
                            update_job_progress_metrics(queue_jobs[job_id])

            proc.wait()

            with state_lock:
                cur_job = queue_jobs.get(job_id)
                job_status = cur_job["status"] if cur_job else "idle"
                was_force_stopped = nodes_registry.get("self", {}).pop("force_stopped", False)

            if (job_status in ("paused", "idle") or was_force_stopped) and proc.returncode != 0:
                with state_lock:
                    if cur_job and str(frame) in cur_job["frames"] and cur_job["frames"][str(frame)]["status"] != "done":
                        cur_job["frames"][str(frame)]["status"] = "waiting"
                        cur_job["frames"][str(frame)]["node_id"] = None
                        cur_job["frames"][str(frame)]["node_name"] = None
                        cur_job["frames"][str(frame)]["started_at"] = None
                    if nodes_registry["self"].get("current_job_id") == job_id:
                        nodes_registry["self"]["busy"] = False
                        nodes_registry["self"]["current_job_id"] = None
                        nodes_registry["self"]["current_frame"] = None
                render_worker_wakeup.set()
                return

            if proc.returncode == 0:
                elapsed = time.time() - start_ts
                record_frame_completed(job_id, "self", frame, elapsed)
            else:
                record_node_crash(job_id, "self", frame, f"Exit code {proc.returncode}" + (" (timeout)" if timed_out else ""))

    except Exception as exc:
        close_self_persistent_session(force=True)
        with state_lock:
            was_force_stopped = nodes_registry.get("self", {}).pop("force_stopped", False)
            cur_job = queue_jobs.get(job_id)
            job_status = cur_job["status"] if cur_job else "idle"
        if was_force_stopped or job_status in ("paused", "idle"):
            with state_lock:
                if cur_job and str(frame) in cur_job["frames"] and cur_job["frames"][str(frame)]["status"] != "done":
                    cur_job["frames"][str(frame)]["status"] = "waiting"
                    cur_job["frames"][str(frame)]["node_id"] = None
                    cur_job["frames"][str(frame)]["node_name"] = None
                    cur_job["frames"][str(frame)]["started_at"] = None
                if "self" in nodes_registry and nodes_registry["self"].get("current_job_id") == job_id:
                    nodes_registry["self"]["busy"] = False
                    nodes_registry["self"]["current_job_id"] = None
                    nodes_registry["self"]["current_frame"] = None
            render_worker_wakeup.set()
        else:
            record_node_crash(job_id, "self", frame, str(exc))
    finally:
        if self_active_process is proc:
            self_active_process = None


# --- HELPER NODE DISPATCH ---
def dispatch_helper_frame(node_id, job_id, frame):
    with state_lock:
        node = nodes_registry.get(node_id)
        job = queue_jobs.get(job_id)
        if not node or not job:
            return
        addr = node["address"]
        node_pw = node.get("password", "")
        ns = get_or_create_node_state(job, node_id)
        ns["status"] = "rendering"
        ns["live_stats"]["frame"] = frame
        helper_settings = copy.deepcopy(job["settings"])
        helper_settings["blender_name"] = server_settings.get("blender_name") or DEFAULT_BLENDER_NAME
        for ui_key in ("available_scenes", "scene_cameras", "scene_active_cameras", "analyzed"):
            helper_settings.pop(ui_key, None)
        payload = {
            "node_id": node_id,
            "master_port": PORT,
            "job_id": job_id,
            "frame": frame,
            "blend_relpath": job.get("blend_relpath") or os.path.basename(job["filepath"]),
            "settings": helper_settings,
        }

    try:
        res = http_json_request(f"http://{addr}/api/node/assign", method="POST", payload=payload, timeout=10.0, password=node_pw)
        if not res.get("accepted"):
            raise RuntimeError(res.get("reason", "Assignment rejected by helper"))
    except Exception as exc:
        err_msg = str(exc)
        is_busy_409 = ("409" in err_msg) or ("busy" in err_msg.lower())
        with state_lock:
            job = queue_jobs.get(job_id)
            if job and str(frame) in job["frames"] and job["frames"][str(frame)]["status"] != "done":
                job["frames"][str(frame)]["status"] = "waiting"
                job["frames"][str(frame)]["node_id"] = None
                job["frames"][str(frame)]["node_name"] = None
                job["frames"][str(frame)]["started_at"] = None
            if node_id in nodes_registry:
                nodes_registry[node_id]["busy"] = False
                nodes_registry[node_id]["current_job_id"] = None
                nodes_registry[node_id]["current_frame"] = None
                if is_busy_409:
                    nodes_registry[node_id]["helper_reports_busy"] = True
                    nodes_registry[node_id]["cancel_cooldown_until"] = time.time() + 2.0
            if job and not is_busy_409:
                append_node_log(job_id, node_id, f"\n[!] Failed to assign frame {frame} to {addr}: {exc}\n")
        render_worker_wakeup.set()


# --- BACKGROUND POLLER & DISTRIBUTED RENDER WORKER ---
def poll_single_helper(node_snapshot):
    nid = node_snapshot["id"]
    addr = node_snapshot["address"]
    node_pw = node_snapshot.get("password", "")
    cur_jid = node_snapshot.get("current_job_id")
    log_offset = node_snapshot.get("last_log_offset", 0)
    last_prev_seq = node_snapshot.get("last_preview_seq", 0)

    url = f"http://{addr}/api/node/info?log_offset={log_offset}"
    if cur_jid:
        url += f"&job_id={urllib.parse.quote(str(cur_jid))}"

    try:
        info = http_json_request(url, method="GET", timeout=2.5, password=node_pw)
        preview_bytes = None
        new_prev_seq = info.get("preview_seq", 0)
        if cur_jid and new_prev_seq > last_prev_seq:
            try:
                preview_bytes = http_get_bytes(f"http://{addr}/api/node/preview", timeout=4.0, password=node_pw)
            except Exception:
                preview_bytes = None

        woke_needed = False
        with state_lock:
            node = nodes_registry.get(nid)
            if not node:
                return
            was_online = node["online"]
            node["online"] = True
            node["offline_strikes"] = 0
            node["last_seen"] = time.time()
            node["helper_reports_busy"] = bool(info.get("busy"))
            if not was_online or not node["helper_reports_busy"]:
                woke_needed = True
            if info.get("node_name"):
                node["name"] = info["node_name"]
            if info.get("sysinfo"):
                node["sysinfo"] = info["sysinfo"]
            if info.get("blenders"):
                node["blenders"] = info["blenders"]

            info_jid = info.get("current_job_id")
            if info_jid and info_jid in queue_jobs and node.get("current_job_id") == info_jid:
                job = queue_jobs[info_jid]
                ns = get_or_create_node_state(job, nid)
                if info.get("live_stats"):
                    ls = dict(info["live_stats"])
                    ls["crashes"] = ns["crashes"]
                    ns["live_stats"] = ls
                chunk = info.get("log_chunk", "")
                if chunk:
                    ns["logs"] += chunk
                    if len(ns["logs"]) > 50000:
                        trim = len(ns["logs"]) - 50000
                        ns["log_base_offset"] = ns.get("log_base_offset", 0) + trim
                        ns["logs"] = ns["logs"][-50000:]
                node["last_log_offset"] = info.get("log_next_offset", log_offset)

                if preview_bytes:
                    preview_dir = os.path.join(WORK_DIR, "previews")
                    node_prev = os.path.join(preview_dir, f"{info_jid}_node_{nid}.png")
                    job_prev = os.path.join(preview_dir, f"{info_jid}.png")
                    for p_path in (node_prev, job_prev):
                        try:
                            tmp_p = p_path + f".{uuid.uuid4().hex[:6]}.tmp"
                            with open(tmp_p, "wb") as pf:
                                pf.write(preview_bytes)
                            os.replace(tmp_p, p_path)
                        except Exception:
                            pass
                    ns["has_preview"] = True
                    ns["preview_ts"] = int(time.time() * 1000)
                    job["has_preview"] = True
                    node["last_preview_seq"] = new_prev_seq

                update_job_progress_metrics(job)

            if node["busy"] and not info.get("busy"):
                if node.get("_idle_seen_at") is None:
                    node["_idle_seen_at"] = time.time()
                elif time.time() - node["_idle_seen_at"] > 3.0:
                    dropped_jid = node.get("current_job_id")
                    dropped_frame = node.get("current_frame")
                    node["busy"] = False
                    node["current_job_id"] = None
                    node["current_frame"] = None
                    node["_idle_seen_at"] = None
                    woke_needed = True
                    if dropped_jid and dropped_frame is not None and dropped_jid in queue_jobs:
                        f_entry = queue_jobs[dropped_jid]["frames"].get(str(dropped_frame))
                        if f_entry and f_entry["status"] == "rendering" and f_entry.get("node_id") == nid:
                            f_entry["status"] = "waiting"
                            f_entry["node_id"] = None
                            f_entry["node_name"] = None
                            f_entry["started_at"] = None
            else:
                node["_idle_seen_at"] = None

            rogue_jid = None
            if info.get("busy") and time.time() >= node.get("cancel_cooldown_until", 0.0):
                h_jid = info.get("current_job_id")
                if not node["enabled"]:
                    rogue_jid = h_jid
                elif h_jid and h_jid not in queue_jobs:
                    rogue_jid = h_jid
                elif h_jid and h_jid in queue_jobs:
                    rj = queue_jobs[h_jid]
                    if (
                            rj["status"] in ("idle", "paused", "done")
                            or nid in rj.get("excluded_nodes", [])
                            or nid not in get_job_allowed_node_ids(rj)
                            or node.get("current_job_id") != h_jid
                    ):
                        rogue_jid = h_jid
                if rogue_jid is not None or (info.get("busy") and not node["busy"]):
                    node["cancel_cooldown_until"] = time.time() + 4.5
                    rogue_jid = h_jid

        if woke_needed:
            render_worker_wakeup.set()

        if rogue_jid is not None:
            def _stop_rogue(a, j, pw):
                try:
                    http_json_request(f"http://{a}/api/node/cancel", method="POST", payload={"job_id": j}, timeout=4.0, password=pw)
                except Exception:
                    pass

            threading.Thread(target=_stop_rogue, args=(addr, rogue_jid, node_pw), daemon=True).start()

    except Exception:
        dropped = None
        with state_lock:
            node = nodes_registry.get(nid)
            if not node:
                return
            node["offline_strikes"] = node.get("offline_strikes", 0) + 1
            if node["offline_strikes"] >= 3:
                node["online"] = False
                if node["busy"]:
                    dropped = (node.get("current_job_id"), node.get("current_frame"))
        if dropped and dropped[0] and dropped[1] is not None:
            record_node_crash(dropped[0], nid, dropped[1], "Helper node disconnected / offline mid-frame")


def node_monitor_worker():
    while True:
        try:
            local_sys = collect_local_sysinfo()
            with state_lock:
                if "self" in nodes_registry:
                    nodes_registry["self"]["sysinfo"] = local_sys
                    nodes_registry["self"]["last_seen"] = time.time()
                helpers = [
                    copy.deepcopy(nodes_registry[nid])
                    for nid in nodes_order
                    if nid in nodes_registry and not nodes_registry[nid].get("is_self")
                ]

            threads = []
            for h in helpers:
                t = threading.Thread(target=poll_single_helper, args=(h,), daemon=True)
                t.start()
                threads.append(t)
            for t in threads:
                t.join(timeout=3.0)
        except Exception:
            pass
        time.sleep(1.5)


def prepare_job_for_rendering(job_id):
    with state_lock:
        job = queue_jobs.get(job_id)
        if not job or job["status"] != "queued":
            return False
        if not job["render_started_at"]:
            job["render_started_at"] = time.time()
        job_snap = copy.deepcopy(job)

    target_blender_cmd = DEFAULT_BLENDER_CMD
    if not job_snap["logs"]:
        append_job_log(job_id, f"Starting distributed render for {job_snap['name']} (Job ID: {job_id})...\n")

    default_keys = ['scene', 'camera', 'renderer', 'start_frame', 'end_frame', 'samples', 'res_x', 'res_y']
    if not job_snap['settings'].get('analyzed') or any(str(job_snap['settings'].get(k)) == 'Default' for k in default_keys):
        append_job_log(job_id, "Analyzing .blend scene to resolve Default parameters...\n")
        upsert_task(f"analyze_{job_id}", job_id, "analyze", "Analyzing .blend", progress=None, detail="Resolving scene defaults...")
        blend_data = analyze_blend(
            job_snap['filepath'],
            blender_cmd=target_blender_cmd,
            scene_name=job_snap['settings'].get('scene', 'Default')
        )
        upsert_task(f"analyze_{job_id}", job_id, "analyze", "Analyzing .blend", progress=100, detail="Resolved", status="done")
        with state_lock:
            job = queue_jobs.get(job_id)
            if not job or job["status"] != "queued":
                return False
            if blend_data:
                job['settings']['available_scenes'] = blend_data.get('scenes', [])
                job['settings']['scene_cameras'] = blend_data.get('scene_cameras', {})
                job['settings']['scene_active_cameras'] = blend_data.get('scene_active_cameras', {})
                job['settings']['analyzed'] = True
                mapping = {
                    'scene': 'active_scene',
                    'camera': 'active_camera',
                    'renderer': 'renderer',
                    'start_frame': 'start_frame',
                    'end_frame': 'end_frame',
                    'samples': 'samples',
                    'res_x': 'res_x',
                    'res_y': 'res_y'
                }
                for s_key, d_key in mapping.items():
                    if str(job['settings'].get(s_key)) == 'Default' and d_key in blend_data:
                        job['settings'][s_key] = blend_data[d_key]
                if str(job['settings'].get('original_start_frame')) == 'Default':
                    job['settings']['original_start_frame'] = job['settings']['start_frame']
                append_job_log(
                    job_id,
                    f"Resolved parameters -> Scene: {job['settings']['scene']}, "
                    f"Engine: {job['settings']['renderer']}, "
                    f"Frames: {job['settings']['start_frame']}-{job['settings']['end_frame']}, "
                    f"Samples: {job['settings']['samples']}, "
                    f"Res: {job['settings']['res_x']}x{job['settings']['res_y']}\n"
                )
            else:
                append_job_log(job_id, "[!] Pre-render analysis failed; proceeding with internal .blend defaults.\n")

    with state_lock:
        job = queue_jobs.get(job_id)
        if not job or job["status"] != "queued":
            return False

        if not job["frames"]:
            s = job["settings"]
            is_anim = bool(s.get("is_animation", True))
            try:
                sf = int(s.get("start_frame"))
            except (ValueError, TypeError):
                sf = 1
            try:
                ef = int(s.get("end_frame"))
            except (ValueError, TypeError):
                ef = sf

            if is_anim:
                if ef < sf:
                    sf, ef = ef, sf
                frame_nums = list(range(sf, ef + 1))
            else:
                frame_nums = [sf]

            res_str = f"{s.get('res_x', 'Default')}x{s.get('res_y', 'Default')}"
            for fn in frame_nums:
                job["frames"][str(fn)] = {
                    "frame": fn,
                    "status": "waiting",
                    "node_id": None,
                    "node_name": None,
                    "render_time": None,
                    "resolution": res_str,
                    "started_at": None,
                    "finished_at": None,
                }
        else:
            for f_entry in job["frames"].values():
                if f_entry["status"] == "rendering":
                    f_entry["status"] = "waiting"
                    f_entry["node_id"] = None
                    f_entry["node_name"] = None
                    f_entry["started_at"] = None

        job["prepared"] = True
        job_snap = copy.deepcopy(job)

    try:
        append_job_log(job_id, "Packaging project for helper nodes...\n")
        create_project_package(job_snap)
        with state_lock:
            if job_id in queue_jobs:
                queue_jobs[job_id]["package_zip"] = job_snap["package_zip"]
                queue_jobs[job_id]["blend_relpath"] = job_snap["blend_relpath"]
    except Exception as exc:
        append_job_log(job_id, f"[!] Warning creating helper package zip: {exc}\n")

    save_queue_cache()
    return True


def render_worker():
    global is_rendering, current_render_id
    last_tick = time.time()
    last_autosave = time.time()

    while True:
        now = time.time()
        dt = now - last_tick
        last_tick = now

        try:
            # 1. Prepare any newly queued jobs
            with state_lock:
                unprepared_jids = [
                    jid for jid in queue_order
                    if jid in queue_jobs
                    and queue_jobs[jid]["status"] == "queued"
                    and not queue_jobs[jid].get("prepared", False)
                ]

            for q_jid in unprepared_jids:
                prepare_job_for_rendering(q_jid)

            # 2. Collect all active jobs (queued & prepared, or rendering) and dispatch frames
            dispatches = []
            jobs_to_finalize = []

            with state_lock:
                active_jids = [
                    jid for jid in queue_order
                    if jid in queue_jobs
                    and queue_jobs[jid]["status"] in ("rendering", "queued")
                    and queue_jobs[jid].get("prepared", False)
                ]

                # Prioritize single-frame jobs first, preserving queue_order within each group
                single_jids = [
                    jid for jid in active_jids
                    if not queue_jobs[jid]["settings"].get("is_animation", True)
                ]
                anim_jids = [
                    jid for jid in active_jids
                    if queue_jobs[jid]["settings"].get("is_animation", True)
                ]
                dispatch_order = single_jids + anim_jids

                for jid in active_jids:
                    job = queue_jobs[jid]
                    if job["status"] == "rendering":
                        job["elapsed_render_sec"] += dt

                    all_frames = list(job["frames"].values())
                    if all_frames and all(fr["status"] == "done" for fr in all_frames):
                        jobs_to_finalize.append(jid)
                        continue

                    allowed_ids = get_job_allowed_node_ids(job)
                    excluded = set(job.get("excluded_nodes", []))
                    tracked_ids = list(dict.fromkeys(allowed_ids + list(job.get("node_states", {}).keys())))
                    for nid in tracked_ids:
                        ns = get_or_create_node_state(job, nid)
                        node_obj = nodes_registry.get(nid)
                        if nid in excluded:
                            ns["status"] = "excluded"
                        elif not node_obj or not node_obj["online"]:
                            ns["status"] = "offline"
                            for fr in all_frames:
                                if fr.get("status") == "rendering" and fr.get("node_id") == nid:
                                    fr["status"] = "waiting"
                                    fr["node_id"] = None
                                    fr["node_name"] = None
                                    fr["started_at"] = None
                            if node_obj and node_obj.get("busy") and node_obj.get("current_job_id") == jid:
                                node_obj["busy"] = False
                                node_obj["current_job_id"] = None
                                node_obj["current_frame"] = None
                        elif node_obj["busy"] and node_obj.get("current_job_id") == jid:
                            ns["status"] = "rendering"
                        elif not node_obj["enabled"] or nid not in allowed_ids:
                            ns["status"] = "disabled"
                        elif ns["status"] != "done":
                            ns["status"] = "idle"

                now_ts = time.time()
                for jid in dispatch_order:
                    if jid in jobs_to_finalize:
                        continue
                    job = queue_jobs[jid]
                    all_frames = list(job["frames"].values())
                    is_anim = bool(job["settings"].get("is_animation", True))
                    in_flight_or_done = any(fr["status"] in ("rendering", "done") for fr in all_frames)

                    waiting_frames = sorted(
                        [fr for fr in all_frames if fr["status"] == "waiting"],
                        key=lambda x: x["frame"]
                    )
                    if not waiting_frames or (not is_anim and in_flight_or_done):
                        continue

                    allowed_ids = get_job_allowed_node_ids(job)
                    excluded = set(job.get("excluded_nodes", []))

                    for nid in allowed_ids:
                        if not waiting_frames:
                            break
                        if nid in excluded:
                            continue
                        node = nodes_registry.get(nid)
                        if (
                            not node
                            or not node["enabled"]
                            or not node["online"]
                            or node["busy"]
                            or node.get("helper_reports_busy")
                            or node.get("stop_after_frame")
                            or now_ts < node.get("cancel_cooldown_until", 0.0)
                        ):
                            continue

                        fr = waiting_frames.pop(0)
                        fr["status"] = "rendering"
                        fr["node_id"] = nid
                        fr["node_name"] = node["name"]
                        fr["started_at"] = now_ts

                        if node.get("last_assigned_job_id") != jid:
                            node["last_log_offset"] = 0
                            node["last_preview_seq"] = 0
                            node["last_assigned_job_id"] = jid

                        node["busy"] = True
                        node["current_job_id"] = jid
                        node["current_frame"] = fr["frame"]
                        node["force_stopped"] = False

                        ns = get_or_create_node_state(job, nid)
                        ns["status"] = "rendering"
                        ns["live_stats"]["frame"] = fr["frame"]
                        dispatches.append((nid, node["is_self"], jid, fr["frame"]))

                        if not is_anim:
                            break

                # 3. Reconcile true status: only 'rendering' if >= 1 node is actually rendering a frame!
                rendering_jids = []
                queued_jids = []
                for jid in active_jids:
                    if jid in jobs_to_finalize:
                        continue
                    job = queue_jobs[jid]
                    all_frames = list(job["frames"].values())
                    has_active_node = any(fr["status"] == "rendering" for fr in all_frames)
                    if has_active_node:
                        job["status"] = "rendering"
                        if not job["render_started_at"]:
                            job["render_started_at"] = now_ts
                        rendering_jids.append(jid)
                    else:
                        job["status"] = "queued"
                        queued_jids.append(jid)
                    update_job_progress_metrics(job)

                is_rendering = len(rendering_jids) > 0
                if not current_render_id or current_render_id not in (rendering_jids + queued_jids):
                    current_render_id = (rendering_jids[0] if rendering_jids else (queued_jids[0] if queued_jids else None))
                elif current_render_id not in rendering_jids and rendering_jids:
                    current_render_id = rendering_jids[0]

            for fin_jid in jobs_to_finalize:
                finalize_job_done(fin_jid)

            for nid, is_self, jid, fn in dispatches:
                if is_self:
                    threading.Thread(target=dispatch_self_frame, args=(jid, fn), daemon=True).start()
                else:
                    threading.Thread(target=dispatch_helper_frame, args=(nid, jid, fn), daemon=True).start()

            if is_rendering and (now - last_autosave >= 10.0):
                save_queue_cache()
                last_autosave = now

        except Exception as e:
            print(f"[Coordinator] Error: {e}")

        render_worker_wakeup.wait(timeout=0.5)
        render_worker_wakeup.clear()


# --- FLASK ROUTES: UI & AUTH ---
@app.route('/', methods=['GET', 'POST'])
def index():
    error = None
    if request.method == 'POST':
        if request.form.get('pin') == PIN_CODE:
            session['logged_in'] = True
            return redirect(url_for('index'))
        else:
            error = "Invalid PIN"
    return render_template('index.html', error=error, server_settings=get_public_server_settings())


@app.route('/logout')
def logout():
    session.pop('logged_in', None)
    return redirect(url_for('index'))


@app.route('/api/sysinfo', methods=['GET'])
@login_required
def sysinfo():
    return jsonify(collect_local_sysinfo())


# --- FLASK ROUTES: NODE MANAGEMENT ---
@app.route('/api/nodes/add', methods=['POST'])
@login_required
def add_helper_node():
    data = request.json or {}
    raw_addr = data.get('address', '')
    helper_pw = str(data.get('password', '') or '')
    addr = normalize_helper_address(raw_addr)
    if not addr:
        return jsonify({"error": "Please provide a valid IP:Port address"}), 400

    with state_lock:
        for n in nodes_registry.values():
            if n["address"].lower() == addr.lower():
                return jsonify({"error": f"Node {addr} is already registered"}), 400

    online = False
    name = addr
    helper_busy = False
    sys_info = {
        "cpu_load": 0, "cpu_temp": "N/A",
        "ram_load": 0, "ram_used": 0, "ram_total": 0,
        "gpu_load": 0, "gpu_temp": 0,
        "disk_load": 0, "disk_free": 0, "disk_total": 0,
    }
    blenders = {}
    try:
        info = http_json_request(f"http://{addr}/api/node/info?log_offset=0", method="GET", timeout=2.5, password=helper_pw)
        online = True
        name = info.get("node_name") or addr
        helper_busy = bool(info.get("busy"))
        sys_info = info.get("sysinfo") or sys_info
        blenders = info.get("blenders") or {}
    except urllib.error.HTTPError as he:
        if he.code in (401, 403):
            return jsonify({"error": "Invalid or missing Helper Password for this node."}), 403
    except Exception:
        pass

    nid = "node_" + re.sub(r'[^a-zA-Z0-9_]', '_', addr) + "_" + uuid.uuid4().hex[:6]
    node_obj = {
        "id": nid,
        "name": name,
        "address": addr,
        "password": helper_pw,
        "is_self": False,
        "enabled": True,
        "online": online,
        "busy": False,
        "helper_reports_busy": helper_busy,
        "current_job_id": None,
        "current_frame": None,
        "stop_after_frame": False,
        "force_stopped": False,
        "cancel_cooldown_until": 0.0,
        "offline_strikes": 0,
        "last_log_offset": 0,
        "last_preview_seq": 0,
        "last_assigned_job_id": None,
        "sysinfo": sys_info,
        "blenders": blenders,
        "last_seen": time.time() if online else 0,
    }
    with state_lock:
        nodes_registry[nid] = node_obj
        nodes_order.append(nid)
    save_nodes_config()
    render_worker_wakeup.set()
    return jsonify({"success": True, "node": node_obj})


@app.route('/api/nodes/remove', methods=['POST'])
@login_required
def remove_helper_node():
    nid = (request.json or {}).get('id')
    if not nid or nid == "self":
        return jsonify({"error": "Cannot remove Self node"}), 400

    addr_to_stop = None
    jid_to_stop = None
    with state_lock:
        node = nodes_registry.get(nid)
        if not node:
            return jsonify({"error": "Node not found"}), 404
        pw_to_stop = node.get("password", "")
        if node.get("busy") and node.get("online"):
            addr_to_stop = node["address"]
            jid_to_stop = node.get("current_job_id")
            cur_f = node.get("current_frame")
            if jid_to_stop in queue_jobs and cur_f is not None:
                fr = queue_jobs[jid_to_stop]["frames"].get(str(cur_f))
                if fr and fr["status"] == "rendering" and fr.get("node_id") == nid:
                    fr["status"] = "waiting"
                    fr["node_id"] = None
                    fr["node_name"] = None
                    fr["started_at"] = None
        if nid in nodes_order:
            nodes_order.remove(nid)
        del nodes_registry[nid]
    save_nodes_config()
    render_worker_wakeup.set()

    if addr_to_stop and jid_to_stop:
        def _cancel_removed(addr, jid, pw):
            try:
                http_json_request(f"http://{addr}/api/node/cancel", method="POST", payload={"job_id": jid}, timeout=3.0, password=pw)
            except Exception:
                pass
        threading.Thread(target=_cancel_removed, args=(addr_to_stop, jid_to_stop, pw_to_stop), daemon=True).start()

    return jsonify({"success": True})


@app.route('/api/nodes/toggle', methods=['POST'])
@login_required
def toggle_node():
    data = request.json or {}
    nid = data.get('id')
    enabled = bool(data.get('enabled', True))

    with state_lock:
        node = nodes_registry.get(nid)
        if not node:
            return jsonify({"error": "Node not found"}), 404
        node["enabled"] = enabled
        node["stop_after_frame"] = False

        if enabled:
            node["force_stopped"] = False
            for job in queue_jobs.values():
                if nid in job.get("excluded_nodes", []):
                    job["excluded_nodes"].remove(nid)
                if nid in job.get("node_states", {}):
                    ns = job["node_states"][nid]
                    ns["crashes_without_progress"] = 0
                    ns["frames_since_reset"] = 0
                    if ns["status"] in ("disabled", "excluded"):
                        ns["status"] = "idle"
        else:
            for job in queue_jobs.values():
                if nid in job.get("node_states", {}):
                    ns = job["node_states"][nid]
                    if ns["status"] in ("idle", "rendering"):
                        ns["status"] = "disabled"

    if not enabled:
        abort_node_current_frame(nid, new_status="disabled")

    save_nodes_config()
    save_queue_cache()
    render_worker_wakeup.set()
    return jsonify({"success": True})


# --- FLASK ROUTES: HELPER CALLBACKS (NO SESSION REQUIRED) ---
@app.route('/api/node/download_project/<job_id>', methods=['GET'])
def node_download_project(job_id):
    with state_lock:
        job = queue_jobs.get(job_id)
        if not job:
            return jsonify({"error": "Job not found"}), 404
        job_snap = copy.deepcopy(job)

    pkg_path = create_project_package(job_snap)
    if not pkg_path or not os.path.exists(pkg_path):
        return jsonify({"error": "Package not available"}), 404
    return send_file(pkg_path, as_attachment=True, download_name=f"{job_id}.zip")


@app.route('/api/node/submit_frame', methods=['POST'])
def node_submit_frame():
    job_id = request.form.get('job_id')
    node_id = request.form.get('node_id')
    frame_raw = request.form.get('frame')
    render_time_raw = request.form.get('render_time')

    if not job_id or not node_id or frame_raw is None:
        return jsonify({"error": "Missing parameters"}), 400

    try:
        frame = int(frame_raw)
    except ValueError:
        return jsonify({"error": "Invalid frame number"}), 400

    render_time_sec = None
    if render_time_raw:
        try:
            render_time_sec = float(render_time_raw)
        except ValueError:
            render_time_sec = None

    with state_lock:
        job = queue_jobs.get(job_id)
        if not job:
            return jsonify({"error": "Job no longer exists"}), 404
        if job["status"] == "idle":
            return jsonify({"ignored": True, "reason": "Job was cancelled"}), 200

    preview_dir = os.path.join(WORK_DIR, "previews")
    frame_out_path = os.path.join(preview_dir, f"{job_id}_{frame:04d}.png")
    job_preview_path = os.path.join(preview_dir, f"{job_id}.png")
    node_preview_path = os.path.join(preview_dir, f"{job_id}_node_{node_id}.png")

    img_file = request.files.get('image')
    if img_file:
        tmp_img = frame_out_path + f".{uuid.uuid4().hex}.tmp"
        img_file.save(tmp_img)
        os.replace(tmp_img, frame_out_path)
        for p_target in (job_preview_path, node_preview_path):
            try:
                shutil.copy2(frame_out_path, p_target)
            except Exception:
                pass

    fon_zip = request.files.get('fon_zip')
    if fon_zip:
        fon_dir = os.path.join(WORK_DIR, "outputs", job_id)
        os.makedirs(fon_dir, exist_ok=True)
        tmp_fon = os.path.join(fon_dir, f"_tmp_{uuid.uuid4().hex}.zip")
        fon_zip.save(tmp_fon)
        try:
            with zipfile.ZipFile(tmp_fon, 'r') as zf:
                for member in zf.infolist():
                    if member.is_dir():
                        continue
                    rel_path = os.path.normpath(member.filename).lstrip("\\/")
                    if rel_path.startswith(".."):
                        continue
                    dest_path = os.path.join(fon_dir, rel_path)
                    os.makedirs(os.path.dirname(dest_path), exist_ok=True)
                    with zf.open(member, 'r') as src, open(dest_path, 'wb') as dst:
                        shutil.copyfileobj(src, dst)
        finally:
            try:
                os.remove(tmp_fon)
            except OSError:
                pass

    with state_lock:
        if node_id in nodes_registry:
            nodes_registry[node_id]["_idle_seen_at"] = None
            if not nodes_registry[node_id]["enabled"]:
                nodes_registry[node_id]["stop_after_frame"] = False

    record_frame_completed(job_id, node_id, frame, render_time_sec)
    append_job_log(job_id, f"[Node {node_id}] Completed frame {frame} ({render_time_sec:.2f}s)\n" if render_time_sec else f"[Node {node_id}] Completed frame {frame}\n")
    return jsonify({"success": True})


@app.route('/api/node/frame_failed', methods=['POST'])
def node_frame_failed():
    data = request.json or {}
    job_id = data.get('job_id')
    node_id = data.get('node_id')
    frame = data.get('frame')
    reason = data.get('reason', 'Helper render failure')
    crashed = bool(data.get('crashed', True))

    if not job_id or not node_id or frame is None:
        return jsonify({"error": "Missing parameters"}), 400

    try:
        frame = int(frame)
    except ValueError:
        return jsonify({"error": "Invalid frame"}), 400

    with state_lock:
        node = nodes_registry.get(node_id)
        if node:
            node["_idle_seen_at"] = None
            node["stop_after_frame"] = False
            if not node["enabled"] or node.get("current_job_id") != job_id:
                crashed = False

    if crashed:
        record_node_crash(job_id, node_id, frame, reason)
    else:
        with state_lock:
            job = queue_jobs.get(job_id)
            if job and str(frame) in job["frames"] and job["frames"][str(frame)]["status"] != "done":
                job["frames"][str(frame)]["status"] = "waiting"
                job["frames"][str(frame)]["node_id"] = None
                job["frames"][str(frame)]["node_name"] = None
                job["frames"][str(frame)]["started_at"] = None
            if node_id in nodes_registry and nodes_registry[node_id].get("current_job_id") == job_id:
                nodes_registry[node_id]["busy"] = False
                nodes_registry[node_id]["current_job_id"] = None
                nodes_registry[node_id]["current_frame"] = None
        render_worker_wakeup.set()

    return jsonify({"success": True})


# --- FLASK ROUTES: FILE EXPLORER & JOBS ---
@app.route('/api/browse', methods=['POST'])
@login_required
def browse():
    if not ALLOW_SERVER_EXPLORER:
        return jsonify({"error": "Server File Explorer is disabled on this host."}), 403
    req_path = request.json.get('path', os.path.expanduser('~'))
    if req_path == '__DRIVES__':
        return jsonify({"current_path": "System Drives", "items": get_drives()})
    if not os.path.exists(req_path):
        req_path = os.path.expanduser('~')

    items = []
    try:
        parent = os.path.dirname(req_path)
        if parent == req_path:
            items.append({"name": "⬅️ Back to Drives", "path": "__DRIVES__", "is_dir": True})
        else:
            items.append({"name": "⬅️ Parent Directory", "path": parent, "is_dir": True})

        for entry in os.scandir(req_path):
            if entry.is_dir():
                items.append({"name": entry.name, "path": entry.path, "is_dir": True})
            elif entry.is_file() and entry.name.lower().endswith(('.blend', '.zip')):
                items.append({"name": entry.name, "path": entry.path, "is_dir": False})
    except PermissionError:
        pass

    items.sort(key=lambda x: (not x['is_dir'], x['name'].lower()))
    return jsonify({"current_path": req_path, "items": items})


@app.route('/api/add_local', methods=['POST'])
@login_required
def add_local():
    if not ALLOW_SERVER_EXPLORER:
        return jsonify({"error": "Server File Explorer is disabled on this host."}), 403
    data = request.json or {}
    filepath = data.get('path')
    analyze = data.get('analyze', True)
    req_folders = data.get('folders') or []
    with state_lock:
        valid_fids = {f["id"] for f in folders_list}
        folders = [str(fid) for fid in req_folders if str(fid) in valid_fids]
    filename = os.path.basename(filepath)
    extract_root = None
    from_local = True
    source_zip = None
    if filepath.lower().endswith('.zip'):
        source_zip = filepath
        extract_folder = os.path.join(WORK_DIR, 'extracts', str(int(time.time() * 1000)))
        filepath = extract_and_find_blend(filepath, extract_folder)
        if not filepath:
            return jsonify({"error": "No .blend found in zip"}), 400
        extract_root = extract_folder
        from_local = False
    job = create_job(filepath, filename, analyze=analyze, extract_root=extract_root, from_local=from_local, source_zip=source_zip, folders=folders)
    return jsonify({"success": True, "job": job})


@app.route('/api/upload', methods=['POST'])
@login_required
def upload_file():
    if 'file' not in request.files:
        return jsonify({"error": "No file"}), 400
    file = request.files['file']
    analyze = request.form.get('analyze') == 'true'
    folders_raw = request.form.get('folders', '[]')
    try:
        req_folders = json.loads(folders_raw) if folders_raw else []
        if not isinstance(req_folders, list):
            req_folders = []
    except Exception:
        req_folders = []
    with state_lock:
        valid_fids = {f["id"] for f in folders_list}
        folders = [str(fid) for fid in req_folders if str(fid) in valid_fids]
    filename = secure_filename(file.filename)
    filepath = os.path.join(WORK_DIR, "uploads", filename)
    file.save(filepath)
    extract_root = None
    source_zip = None
    if filepath.lower().endswith('.zip'):
        source_zip = filepath
        extract_folder = os.path.join(WORK_DIR, 'extracts', str(int(time.time() * 1000)))
        filepath = extract_and_find_blend(filepath, extract_folder)
        if not filepath:
            return jsonify({"error": "No .blend found"}), 400
        extract_root = extract_folder
    job = create_job(filepath, filename, analyze=analyze, extract_root=extract_root, from_local=False, source_zip=source_zip, folders=folders)
    return jsonify({"success": True, "job": job})


@app.after_request
def compress_json_response(response):
    if (
        response.status_code < 200
        or response.status_code >= 300
        or response.direct_passthrough
        or "Content-Encoding" in response.headers
        or "gzip" not in request.headers.get("Accept-Encoding", "").lower()
    ):
        return response
    ctype = response.content_type or ""
    if "application/json" not in ctype and "text/html" not in ctype:
        return response
    data = response.get_data()
    if len(data) < 512:
        return response
    compressed = gzip.compress(data, compresslevel=5)
    response.set_data(compressed)
    response.headers["Content-Encoding"] = "gzip"
    response.headers["Content-Length"] = str(len(compressed))
    response.headers["Vary"] = "Accept-Encoding"
    return response


@app.route('/api/job/<job_id>/node/<node_id>/logs', methods=['GET'])
@login_required
def get_job_node_logs(job_id, node_id):
    try:
        offset = int(request.args.get('offset', 0))
    except (TypeError, ValueError):
        offset = 0
    with state_lock:
        job = queue_jobs.get(job_id)
        if not job:
            return jsonify({"error": "Job not found"}), 404
        ns = job.get("node_states", {}).get(node_id)
        if not ns:
            return jsonify({"logs": "", "next_offset": 0, "reset": True})
        base = int(ns.get("log_base_offset", 0))
        full_text = ns.get("logs", "")
        end_offset = base + len(full_text)
        if offset < base or offset > end_offset:
            return jsonify({"logs": full_text, "next_offset": end_offset, "reset": True})
        rel = offset - base
        return jsonify({"logs": full_text[rel:], "next_offset": end_offset, "reset": False})


@app.route('/api/server_settings', methods=['GET', 'POST'])
@login_required
def api_server_settings():
    global server_settings_version
    if request.method == 'GET':
        return jsonify({
            "server_settings": get_public_server_settings(),
            "settings_version": server_settings_version,
            "blender_conflicts": get_blender_conflicts(),
        })

    data = request.json or {}
    current_pin = str(data.get("current_pin", ""))
    if current_pin != PIN_CODE:
        return jsonify({"error": "Invalid current PIN. Server settings were not modified."}), 403

    try:
        poll_ms = max(500, min(30000, int(data.get("poll_interval_ms", 2000))))
    except (TypeError, ValueError):
        poll_ms = 2000

    try:
        helper_port = max(1, min(65535, int(data.get("default_helper_port", 9001))))
    except (TypeError, ValueError):
        helper_port = 9001

    try:
        max_pkg_gb = max(0.05, min(100.0, float(data.get("max_package_gb", 2.0))))
    except (TypeError, ValueError):
        max_pkg_gb = 2.0

    req_blender = str(data.get("blender_name") or "").strip()
    vis_in = data.get("ui_visibility") if isinstance(data.get("ui_visibility"), dict) else {}

    with state_lock:
        if req_blender and req_blender in AVAILABLE_BLENDERS:
            server_settings["blender_name"] = req_blender
        server_settings["poll_interval_ms"] = poll_ms
        server_settings["default_helper_port"] = helper_port
        server_settings["max_package_gb"] = round(max_pkg_gb, 2)
        server_settings["auto_focus_active_render"] = bool(data.get("auto_focus_active_render", True))

        vis = server_settings.setdefault("ui_visibility", dict(DEFAULT_UI_VISIBILITY))
        for k in DEFAULT_UI_VISIBILITY:
            if k in vis_in:
                vis[k] = bool(vis_in[k])

        _apply_server_settings_globals()
        server_settings_version += 1

    save_server_settings()
    return jsonify({
        "success": True,
        "server_settings": get_public_server_settings(),
        "settings_version": server_settings_version,
        "blender_conflicts": get_blender_conflicts(),
    })


@app.route('/api/server_settings/test_discord', methods=['POST'])
@login_required
def test_discord_webhook():
    data = request.json or {}
    if str(data.get("current_pin", "")) != PIN_CODE:
        return jsonify({"error": "Invalid current PIN."}), 403

    target_url = str(data.get("discord_webhook_url") or DISCORD_WEBHOOK_URL).strip()
    if not target_url or not target_url.startswith(("http://", "https://")):
        return jsonify({"error": "Please enter a valid Discord Webhook URL."}), 400

    site = server_settings.get("site_name", "WDSRender")
    payload = {
        "embeds": [{
            "title": f"{site} — Webhook Test",
            "description": "Discord notifications are configured and reachable from the server.",
            "color": 0x3B82F6,
            "timestamp": datetime.now(timezone.utc).isoformat(),
        }]
    }
    try:
        req = urllib.request.Request(
            target_url,
            data=json.dumps(payload).encode("utf-8"),
            headers={"Content-Type": "application/json", "User-Agent": "BlenderRenderQueue/1.0"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=15) as resp:
            if 200 <= resp.status < 300:
                return jsonify({"success": True})
            return jsonify({"error": f"Unexpected HTTP {resp.status}"}), 500
    except urllib.error.HTTPError as e:
        err_body = e.read().decode("utf-8", errors="replace")
        return jsonify({"error": f"Discord HTTP {e.code}: {err_body}"}), 400
    except Exception as e:
        return jsonify({"error": str(e)}), 500


@app.route('/api/status', methods=['GET'])
@login_required
def get_status():
    preview_dir = os.path.join(WORK_DIR, "previews")
    req_job_id = (request.args.get('job_id') or '').strip()
    req_grid_sig = (request.args.get('grid_sig') or '').strip()
    req_settings_ver = (request.args.get('settings_ver') or '').strip()
    req_folders_ver = (request.args.get('folders_ver') or '').strip()
    include_init = request.args.get('init') == '1'

    with state_lock:
        valid_jids = [jid for jid in queue_order if jid in queue_jobs]
        detail_jid = req_job_id if req_job_id in queue_jobs else None
        if not detail_jid and valid_jids:
            detail_jid = (
                next((jid for jid in valid_jids if queue_jobs[jid].get("status") == "rendering"), None)
                or next((jid for jid in valid_jids if queue_jobs[jid].get("status") == "queued"), None)
                or valid_jids[0]
            )

        jobs_out = []
        for jid in valid_jids:
            job = queue_jobs[jid]
            if jid == detail_jid:
                _sync_job_node_previews(job)
                vid_info = get_job_preview_video_info(jid)
                job['has_video'] = vid_info["has_full"]

                frames_dict = job.get("frames", {})
                frame_grid = [copy.deepcopy(frames_dict[k]) for k in sorted(frames_dict.keys(), key=lambda x: int(x))]
                grid_sig = format(
                    zlib.crc32(json.dumps(frame_grid, sort_keys=True, separators=(',', ':')).encode('utf-8')) & 0xffffffff,
                    '08x'
                )

                node_states_out = {}
                for nid, ns in job.get("node_states", {}).items():
                    ns_copy = copy.deepcopy(ns)
                    ns_copy.pop("logs", None)
                    node_states_out[nid] = ns_copy

                j_out = {
                    "id": job["id"],
                    "name": job["name"],
                    "status": job["status"],
                    "progress": job["progress"],
                    "source_zip": job.get("source_zip"),
                    "has_preview": job.get("has_preview", False),
                    "has_video": job.get("has_video", False),
                    "has_preview_video": vid_info["has_any"],
                    "preview_video_source": vid_info["source"],
                    "preview_video_ts": vid_info["mtime_ms"],
                    "settings": copy.deepcopy(job.get("settings", {})),
                    "resolved_nodes": get_job_allowed_node_ids(job),
                    "excluded_nodes": list(job.get("excluded_nodes", [])),
                    "folders": list(job.get("folders", [])),
                    "node_states": node_states_out,
                    "render_started_at": job.get("render_started_at"),
                    "render_finished_at": job.get("render_finished_at"),
                    "elapsed_render_sec": job.get("elapsed_render_sec", 0.0),
                    "estimated_remaining_sec": job.get("estimated_remaining_sec"),
                    "active_node_count": job.get("active_node_count", 0),
                    "grid_sig": grid_sig,
                    "is_summary": False,
                }
                if req_job_id == detail_jid and req_grid_sig and req_grid_sig == grid_sig:
                    j_out["frame_grid_unchanged"] = True
                else:
                    j_out["frame_grid_unchanged"] = False
                    j_out["frame_grid"] = frame_grid
                jobs_out.append(j_out)
            else:
                jobs_out.append({
                    "id": job["id"],
                    "name": job["name"],
                    "status": job["status"],
                    "progress": job["progress"],
                    "source_zip": job.get("source_zip"),
                    "settings": copy.deepcopy(job.get("settings", {})),
                    "resolved_nodes": get_job_allowed_node_ids(job),
                    "folders": list(job.get("folders", [])),
                    "is_summary": True,
                })

        nodes_out = []
        for nid in nodes_order:
            n = nodes_registry.get(nid)
            if not n:
                continue
            n_copy = copy.deepcopy(n)
            nodes_out.append(n_copy)

        resp_payload = {
            "jobs": jobs_out,
            "nodes": nodes_out,
            "is_rendering": is_rendering,
            "current_render_id": current_render_id,
            "detail_job_id": detail_jid,
            "settings_version": server_settings_version,
            "folders_version": folders_version,
            "tasks": get_active_tasks_snapshot(detail_jid),
            "trash_count": len(trash_order),
            "blender_conflicts": get_blender_conflicts(),
        }
        if include_init:
            resp_payload["ip_prefs"] = get_ip_prefs(get_client_ip())
        if include_init or req_settings_ver != str(server_settings_version):
            resp_payload["available_blenders"] = AVAILABLE_BLENDERS
            resp_payload["server_settings"] = get_public_server_settings()
        if include_init or req_folders_ver != str(folders_version):
            resp_payload["folders"] = copy.deepcopy(folders_list)
        return jsonify(resp_payload)


@app.route('/api/analyze_job', methods=['POST'])
@login_required
def analyze_job_route():
    data = request.json or {}
    job_id = data.get('id')
    req_scene = data.get('scene', 'Default') or 'Default'
    with state_lock:
        job = queue_jobs.get(job_id)
        if not job:
            return jsonify({"error": "Job not found"}), 404
        filepath = job["filepath"]
        blender_cmd = DEFAULT_BLENDER_CMD

    blend_data = analyze_blend(filepath, blender_cmd=blender_cmd, scene_name=req_scene)
    if not blend_data:
        return jsonify({"error": "Blender analysis failed for this file."}), 500

    with state_lock:
        job = queue_jobs.get(job_id)
        if not job:
            return jsonify({"error": "Job not found"}), 404
        s = job["settings"]
        s["available_scenes"] = blend_data.get("scenes", [])
        s["scene_cameras"] = blend_data.get("scene_cameras", {})
        s["scene_active_cameras"] = blend_data.get("scene_active_cameras", {})
        s["analyzed"] = True
        mapping = {
            "scene": "active_scene",
            "camera": "active_camera",
            "renderer": "renderer",
            "start_frame": "start_frame",
            "end_frame": "end_frame",
            "samples": "samples",
            "res_x": "res_x",
            "res_y": "res_y",
        }
        for s_key, d_key in mapping.items():
            if str(s.get(s_key, "Default")) == "Default" and d_key in blend_data:
                s[s_key] = blend_data[d_key]
        if str(s.get("original_start_frame", "Default")) == "Default":
            s["original_start_frame"] = s["start_frame"]
        updated_settings = copy.deepcopy(s)

    save_queue_cache()
    return jsonify({"success": True, "settings": updated_settings})


@app.route('/api/update_settings', methods=['POST'])
@login_required
def update_settings():
    data = request.json or {}
    job_id = data.get('id')
    removed_nids = []
    with state_lock:
        if job_id not in queue_jobs:
            return jsonify({"error": "Job not found"}), 404
        job = queue_jobs[job_id]
        new_settings = data.get('settings', {})
        new_settings.pop('blender_name', None)
        new_settings.pop('blender_cmd', None)
        if 'start_frame' in new_settings:
            new_settings['original_start_frame'] = new_settings['start_frame']
        job['settings'].update(new_settings)
        job['settings'].pop('blender_name', None)
        job['settings'].pop('blender_cmd', None)

        selected_nodes = new_settings.get('nodes')
        if isinstance(selected_nodes, list):
            for nid in selected_nodes:
                if nid in job['excluded_nodes']:
                    job['excluded_nodes'].remove(nid)
                ns = get_or_create_node_state(job, nid)
                ns["crashes_without_progress"] = 0
                ns["frames_since_reset"] = 0
                if ns["status"] in ("excluded", "disabled"):
                    ns["status"] = "idle"
            removed_nids = [
                nid for nid, n in nodes_registry.items()
                if (n.get("busy") or n.get("helper_reports_busy"))
                   and n.get("current_job_id") == job_id
                   and nid not in selected_nodes
            ]
            for nid in list(job.get("node_states", {}).keys()):
                if nid not in selected_nodes and job["node_states"][nid]["status"] in ("idle", "rendering"):
                    job["node_states"][nid]["status"] = "disabled"

    for r_nid in removed_nids:
        abort_node_current_frame(r_nid, target_job_id=job_id, new_status="disabled")

    save_queue_cache()
    render_worker_wakeup.set()
    return jsonify({"success": True})


@app.route('/api/reorder_queue', methods=['POST'])
@login_required
def reorder_queue():
    new_order = request.json.get('order', [])
    with state_lock:
        valid_order = [jid for jid in new_order if jid in queue_jobs]
        for jid in queue_order:
            if jid in queue_jobs and jid not in valid_order:
                valid_order.append(jid)
        queue_order[:] = valid_order
    save_queue_cache()
    return jsonify({"success": True, "order": queue_order})


@app.route('/api/delete_frames', methods=['POST'])
@login_required
def delete_frames():
    data = request.json or {}
    job_id = data.get('job_id')
    mode = data.get('mode', 'single')
    target_frame = data.get('frame')
    target_node_id = data.get('node_id')

    if not job_id:
        return jsonify({"error": "Missing job_id"}), 400

    aborts = []
    with state_lock:
        job = queue_jobs.get(job_id)
        if not job:
            return jsonify({"error": "Job not found"}), 404

        frames_dict = job.get("frames", {})
        target_keys = []
        if mode == 'single':
            if target_frame is None:
                return jsonify({"error": "Missing frame number"}), 400
            fk = str(int(target_frame))
            if fk in frames_dict:
                target_keys.append(fk)
        elif mode == 'node':
            if not target_node_id:
                return jsonify({"error": "Missing node_id"}), 400
            for fk, fr in frames_dict.items():
                if fr.get("node_id") == target_node_id:
                    target_keys.append(fk)
        else:
            return jsonify({"error": "Invalid mode"}), 400

        if not target_keys:
            return jsonify({"error": "No matching frames found to delete"}), 404

        # Check if any targeted frame is currently rendering on a node
        for fk in target_keys:
            fr = frames_dict[fk]
            if fr.get("status") == "rendering" and fr.get("node_id"):
                aborts.append(fr["node_id"])

    for nid in set(aborts):
        abort_node_current_frame(nid, target_job_id=job_id, new_status="idle")

    preview_dir = os.path.join(WORK_DIR, "previews")
    safe_jid = secure_filename(job_id)
    deleted_frame_nums = []

    with state_lock:
        job = queue_jobs.get(job_id)
        if not job:
            return jsonify({"error": "Job not found"}), 404

        frames_dict = job.get("frames", {})
        is_anim = bool(job.get("settings", {}).get("is_animation", True))

        for fk in target_keys:
            fr = frames_dict.get(fk)
            if not fr:
                continue
            fnum = int(fr["frame"])
            deleted_frame_nums.append(fnum)
            fr["status"] = "waiting"
            fr["node_id"] = None
            fr["node_name"] = None
            fr["render_time"] = None
            fr["started_at"] = None
            fr["finished_at"] = None

            # Delete rendered PNG files on host
            candidates = [
                os.path.join(preview_dir, f"{safe_jid}_{fnum:04d}.png"),
                os.path.join(preview_dir, f"{safe_jid}_{fnum}.png"),
            ]
            if not is_anim:
                candidates.append(os.path.join(preview_dir, f"{safe_jid}_.png"))
            for p in candidates:
                if os.path.exists(p):
                    try:
                        os.remove(p)
                    except OSError:
                        pass

        deleted_set = set(deleted_frame_nums)
        job["frame_times"] = [ft for ft in job.get("frame_times", []) if ft.get("frame") not in deleted_set]
        for ns in job.get("node_states", {}).values():
            ns["frame_times"] = [ft for ft in ns.get("frame_times", []) if ft.get("frame") not in deleted_set]
            if ns.get("status") in ("done", "paused"):
                ns["status"] = "idle"

        # Remove stale compiled ZIP/MP4 so fresh ones can be generated
        for stale in (
            os.path.join(preview_dir, f"{safe_jid}_frames.zip"),
            os.path.join(preview_dir, f"{safe_jid}.mp4"),
            os.path.join(preview_dir, f"{safe_jid}_discord.mp4"),
        ):
            if os.path.exists(stale):
                try:
                    os.remove(stale)
                except OSError:
                    pass

        job["has_video"] = False
        job["render_finished_at"] = None
        job["prepared"] = True
        if job["status"] not in ("rendering", "queued"):
            job["status"] = "queued"

        for nid in list(job.get("node_states", {}).keys()):
            if _find_latest_done_frame_for_node(job, nid) is None:
                np_path = os.path.join(preview_dir, f"{safe_jid}_node_{secure_filename(str(nid))}.png")
                if os.path.exists(np_path):
                    try:
                        os.remove(np_path)
                    except OSError:
                        pass
        _sync_job_node_previews(job)
        update_job_progress_metrics(job)
        msg = (
            f"\n[User] Deleted frame {deleted_frame_nums[0]} from host and queued for re-render.\n"
            if mode == "single"
            else f"\n[User] Deleted {len(deleted_frame_nums)} frame(s) from node '{target_node_id}' and queued for re-render.\n"
        )
        job["logs"] += msg

    save_queue_cache()
    render_worker_wakeup.set()
    return jsonify({"success": True, "deleted_count": len(deleted_frame_nums)})


@app.route('/api/queue_action', methods=['POST'])
@login_required
def queue_action():
    global self_active_process
    action = request.json.get('action')
    job_id = request.json.get('id')

    if action == 'delete' and job_id in queue_jobs:
        can_del = False
        with state_lock:
            job = queue_jobs[job_id]
            if job['status'] != 'rendering':
                can_del = True
                job["prev_status"] = job["status"]
                if job["status"] == "queued":
                    job["status"] = "paused" if job.get("frames") else "idle"
                job["deleted_at"] = time.time()
                if job_id in queue_order:
                    queue_order.remove(job_id)
                del queue_jobs[job_id]
                trash_jobs[job_id] = job
                if job_id in trash_order:
                    trash_order.remove(job_id)
                trash_order.insert(0, job_id)
        if can_del:
            cleanup_helpers_for_job(job_id)
            save_queue_cache()
            render_worker_wakeup.set()

    elif action == 'render_single' and job_id in queue_jobs:
        with state_lock:
            job = queue_jobs[job_id]
            prev_status = job['status']
            if prev_status in ['done', 'failed', 'idle']:
                if 'original_start_frame' in job['settings']:
                    job['settings']['start_frame'] = job['settings']['original_start_frame']
                job['progress'] = 0
                job['frames'] = {}
                job['frame_times'] = []
                job['node_states'] = {}
                job['excluded_nodes'] = []
                job['elapsed_render_sec'] = 0.0
                job['estimated_remaining_sec'] = None
                job['render_started_at'] = None
                job['render_finished_at'] = None
                job['logs'] = ""
                job['prepared'] = False
            else:
                job['prepared'] = bool(job.get('frames'))
            job['status'] = 'queued'
        save_queue_cache()
        render_worker_wakeup.set()

    elif action == 'render_all':
        with state_lock:
            for jid in queue_order:
                if jid in queue_jobs and queue_jobs[jid]['status'] in ['idle', 'failed']:
                    job = queue_jobs[jid]
                    if 'original_start_frame' in job['settings']:
                        job['settings']['start_frame'] = job['settings']['original_start_frame']
                    job['progress'] = 0
                    job['frames'] = {}
                    job['frame_times'] = []
                    job['node_states'] = {}
                    job['excluded_nodes'] = []
                    job['elapsed_render_sec'] = 0.0
                    job['estimated_remaining_sec'] = None
                    job['render_started_at'] = None
                    job['render_finished_at'] = None
                    job['logs'] = ""
                    job['prepared'] = False
                    job['status'] = 'queued'
        save_queue_cache()
        render_worker_wakeup.set()

    elif action == 'pause' and job_id in queue_jobs:
        helper_addrs = []
        with state_lock:
            job = queue_jobs[job_id]
            if job['status'] in ('rendering', 'queued'):
                job['status'] = 'paused'
                job['logs'] += "\n\n[||] RENDER PAUSED BY USER\n"

                for f_entry in job.get("frames", {}).values():
                    if f_entry["status"] == "rendering":
                        f_entry["status"] = "waiting"
                        f_entry["node_id"] = None
                        f_entry["node_name"] = None
                        f_entry["started_at"] = None

                active_frame_nids = {
                    fr.get("node_id") for fr in job.get("frames", {}).values()
                    if fr.get("status") == "rendering" and fr.get("node_id")
                }
                for nid, n in nodes_registry.items():
                    if n.get("current_job_id") == job_id or nid in active_frame_nids:
                        if n.get("is_self"):
                            n["force_stopped"] = True
                            if self_active_process and self_active_process.poll() is None:
                                try:
                                    self_active_process.terminate()
                                except Exception:
                                    pass
                            close_self_persistent_session(force=True)
                        elif n.get("online"):
                            helper_addrs.append((n["address"], n.get("password", "")))
                            n["helper_reports_busy"] = True
                            n["cancel_cooldown_until"] = time.time() + 4.5
                        n["busy"] = False
                        n["current_job_id"] = None
                        n["current_frame"] = None
                        n["stop_after_frame"] = False
                        ns = get_or_create_node_state(job, nid)
                        ns["status"] = "paused"

                for ns in job.get("node_states", {}).values():
                    if ns["status"] == "rendering":
                        ns["status"] = "paused"

                update_job_progress_metrics(job)

        save_queue_cache()
        render_worker_wakeup.set()

        for addr, pw in helper_addrs:
            def _pause_h(a, j, p):
                try:
                    http_json_request(f"http://{a}/api/node/cancel", method="POST", payload={"job_id": j}, timeout=5.0, password=p)
                except Exception:
                    pass
            threading.Thread(target=_pause_h, args=(addr, job_id, pw), daemon=True).start()

    elif action == 'cancel' and job_id in queue_jobs:
        helper_addrs = []
        with state_lock:
            job = queue_jobs[job_id]
            if job['status'] in ('rendering', 'queued', 'paused'):
                job['status'] = 'idle'
                job['prepared'] = False
                if 'original_start_frame' in job['settings']:
                    job['settings']['start_frame'] = job['settings']['original_start_frame']
                active_frame_nids = {
                    fr.get("node_id") for fr in job.get("frames", {}).values()
                    if fr.get("status") == "rendering" and fr.get("node_id")
                }
                job['progress'] = 0
                job['frames'] = {}
                job['active_node_count'] = 0
                job['estimated_remaining_sec'] = None
                job['logs'] += "\n\n[!] RENDER FORCE CANCELLED BY USER\n"

                for nid, n in nodes_registry.items():
                    if n.get("current_job_id") == job_id or nid in active_frame_nids:
                        if n.get("is_self"):
                            n["force_stopped"] = True
                            if self_active_process and self_active_process.poll() is None:
                                try:
                                    self_active_process.terminate()
                                except Exception:
                                    pass
                            close_self_persistent_session(force=True)
                        elif n.get("online"):
                            helper_addrs.append((n["address"], n.get("password", "")))
                            n["helper_reports_busy"] = True
                            n["cancel_cooldown_until"] = time.time() + 4.5
                        n["busy"] = False
                        n["current_job_id"] = None
                        n["current_frame"] = None
                        n["stop_after_frame"] = False

                for ns in job.get("node_states", {}).values():
                    if ns["status"] in ("rendering", "paused"):
                        ns["status"] = "idle"

        save_queue_cache()
        render_worker_wakeup.set()

        for addr, pw in helper_addrs:
            def _cancel_h(a, j, p):
                try:
                    http_json_request(f"http://{a}/api/node/cancel", method="POST", payload={"job_id": j}, timeout=5.0, password=p)
                except Exception:
                    pass
            threading.Thread(target=_cancel_h, args=(addr, job_id, pw), daemon=True).start()

    return jsonify({"success": True})


@app.route('/api/task_status/<task_id>', methods=['GET'])
@login_required
def get_task_status(task_id):
    with state_lock:
        t = active_tasks.get(task_id)
        if not t:
            return jsonify({"error": "Task not found"}), 404
        return jsonify({"task": copy.deepcopy(t)})


@app.route('/api/generate_video', methods=['POST'])
@login_required
def generate_video():
    if not FFMPEG_AVAILABLE:
        return jsonify({"error": "imageio-ffmpeg is not installed. Run 'pip install imageio-ffmpeg' and restart the server to use this feature."}), 500

    job_id = (request.json or {}).get('id')
    if not job_id or job_id not in queue_jobs:
        return jsonify({"error": "Job not found"}), 404

    preview_dir = os.path.join(WORK_DIR, "previews")
    files = sorted(glob.glob(os.path.join(preview_dir, f"{job_id}_[0-9]*.png")))
    if not files:
        return jsonify({"error": "No rendered frames found to construct a video."}), 400

    task_id = f"mp4_{job_id}"
    with state_lock:
        existing = active_tasks.get(task_id)
        if existing and existing.get("status") == "running":
            return jsonify({"success": True, "task_id": task_id, "already_running": True})

    total_frames = len(files)
    upsert_task(task_id, job_id, "mp4", "Rendering MP4", progress=0, detail=f"0 / {total_frames} frames")

    def _run_mp4():
        output_mp4 = os.path.join(preview_dir, f"{job_id}.mp4")
        concat_file = os.path.join(preview_dir, f"{job_id}_concat.txt")
        if os.path.exists(output_mp4):
            try:
                os.remove(output_mp4)
            except OSError:
                pass
        try:
            with open(concat_file, "w", encoding="utf-8") as f:
                for file in files:
                    f.write(f"file '{os.path.basename(file)}'\n")
                    f.write("duration 0.0416666666666667\n")
                f.write(f"file '{os.path.basename(files[-1])}'\n")

            ffmpeg_exe = imageio_ffmpeg.get_ffmpeg_exe()
            cmd = [
                ffmpeg_exe, '-y',
                '-f', 'concat',
                '-safe', '0',
                '-i', concat_file,
                '-c:v', 'libx264',
                '-r', '24',
                '-pix_fmt', 'yuv420p',
                '-progress', 'pipe:1',
                '-nostats',
                output_mp4,
            ]
            _run_ffmpeg_with_progress(
                cmd,
                preview_dir,
                total_frames,
                on_progress=lambda pct, cur_f, tot_f: upsert_task(
                    task_id, job_id, "mp4", "Rendering MP4",
                    progress=pct, detail=f"Frame {cur_f} / {tot_f}",
                ),
            )
            if os.path.exists(output_mp4) and os.path.getsize(output_mp4) > 1024:
                with state_lock:
                    if job_id in queue_jobs:
                        queue_jobs[job_id]['has_video'] = True
                save_queue_cache()
                upsert_task(task_id, job_id, "mp4", "Rendering MP4", progress=100, detail=f"Ready ({total_frames} frames)", status="done")
            else:
                upsert_task(task_id, job_id, "mp4", "Rendering MP4", progress=0, detail="Video generated was empty", status="error", error="Video generated was empty or failed.")
        except Exception as e:
            upsert_task(task_id, job_id, "mp4", "Rendering MP4", progress=0, detail=str(e), status="error", error=str(e))
        finally:
            if os.path.exists(concat_file):
                try:
                    os.remove(concat_file)
                except OSError:
                    pass

    threading.Thread(target=_run_mp4, daemon=True).start()
    return jsonify({"success": True, "task_id": task_id})


@app.route('/api/prepare_zip', methods=['POST'])
@login_required
def prepare_zip():
    job_id = (request.json or {}).get('id')
    if not job_id or job_id not in queue_jobs:
        return jsonify({"error": "Job not found"}), 404

    preview_dir = os.path.join(WORK_DIR, "previews")
    files = sorted(glob.glob(os.path.join(preview_dir, f"{job_id}_[0-9]*.png")))
    if not files:
        return jsonify({"error": "No frames exist to ZIP"}), 400

    task_id = f"zip_{job_id}"
    with state_lock:
        existing = active_tasks.get(task_id)
        if existing and existing.get("status") == "running":
            return jsonify({"success": True, "task_id": task_id, "already_running": True})

    total_files = len(files)
    upsert_task(task_id, job_id, "zip", "Packing Sequence ZIP", progress=0, detail=f"0 / {total_files} frames")

    def _run_zip():
        zip_path = os.path.join(preview_dir, f"{job_id}_frames.zip")
        tmp_zip = zip_path + ".tmp"
        try:
            with zipfile.ZipFile(tmp_zip, 'w', zipfile.ZIP_DEFLATED) as zf:
                for idx, f in enumerate(files, 1):
                    zf.write(f, os.path.basename(f))
                    pct = int((idx / total_files) * 100)
                    upsert_task(task_id, job_id, "zip", "Packing Sequence ZIP", progress=pct, detail=f"Packing {idx} / {total_files} frames")
            os.replace(tmp_zip, zip_path)
            upsert_task(
                task_id, job_id, "zip", "Packing Sequence ZIP",
                progress=100, detail=f"Ready ({total_files} frames)",
                status="done", download_url=f"/api/download_zip/{job_id}?ready=1",
            )
        except Exception as e:
            if os.path.exists(tmp_zip):
                try:
                    os.remove(tmp_zip)
                except OSError:
                    pass
            upsert_task(task_id, job_id, "zip", "Packing Sequence ZIP", progress=0, detail=str(e), status="error", error=str(e))

    threading.Thread(target=_run_zip, daemon=True).start()
    return jsonify({"success": True, "task_id": task_id})


@app.route('/api/download_zip/<job_id>', methods=['GET'])
def download_zip(job_id):
    if not session.get('logged_in'):
        return jsonify({"error": "Unauthorized"}), 401

    preview_dir = os.path.join(WORK_DIR, "previews")
    zip_path = os.path.join(preview_dir, f"{job_id}_frames.zip")
    if request.args.get('ready') == '1' and os.path.exists(zip_path):
        return send_file(zip_path, as_attachment=True, download_name=f"{job_id}_frames.zip")

    files = sorted(glob.glob(os.path.join(preview_dir, f"{job_id}_[0-9]*.png")))
    if not files:
        return "No frames exist to ZIP", 404

    with zipfile.ZipFile(zip_path, 'w', zipfile.ZIP_DEFLATED) as zf:
        for f in files:
            zf.write(f, os.path.basename(f))

    return send_file(zip_path, as_attachment=True, download_name=f"{job_id}_frames.zip")


@app.route('/api/prepare_fon', methods=['POST'])
@login_required
def prepare_fon():
    job_id = (request.json or {}).get('id')
    if not job_id or job_id not in queue_jobs:
        return jsonify({"error": "Job not found"}), 404

    fon_dir = os.path.join(WORK_DIR, "outputs", job_id)
    if not os.path.exists(fon_dir) or not os.listdir(fon_dir):
        return jsonify({"error": "No File Output Nodes output data exists for this project."}), 404

    all_files = []
    for root, _, files in os.walk(fon_dir):
        for fn in files:
            full = os.path.join(root, fn)
            arc = os.path.relpath(full, fon_dir)
            all_files.append((full, arc))

    if not all_files:
        return jsonify({"error": "No File Output Nodes output files found."}), 404

    task_id = f"fon_{job_id}"
    with state_lock:
        existing = active_tasks.get(task_id)
        if existing and existing.get("status") == "running":
            return jsonify({"success": True, "task_id": task_id, "already_running": True})

    total_files = len(all_files)
    upsert_task(task_id, job_id, "fon", "Packing FON Outputs", progress=0, detail=f"0 / {total_files} files")

    def _run_fon():
        zip_path = os.path.join(WORK_DIR, "outputs", f"{job_id}_FON.zip")
        tmp_zip = zip_path + ".tmp"
        try:
            with zipfile.ZipFile(tmp_zip, 'w', zipfile.ZIP_DEFLATED) as zf:
                for idx, (full, arc) in enumerate(all_files, 1):
                    zf.write(full, arc)
                    pct = int((idx / total_files) * 100)
                    upsert_task(task_id, job_id, "fon", "Packing FON Outputs", progress=pct, detail=f"Packing {idx} / {total_files} files")
            os.replace(tmp_zip, zip_path)
            upsert_task(
                task_id, job_id, "fon", "Packing FON Outputs",
                progress=100, detail=f"Ready ({total_files} files)",
                status="done", download_url=f"/api/download_fon/{job_id}?ready=1",
            )
        except Exception as e:
            if os.path.exists(tmp_zip):
                try:
                    os.remove(tmp_zip)
                except OSError:
                    pass
            upsert_task(task_id, job_id, "fon", "Packing FON Outputs", progress=0, detail=str(e), status="error", error=str(e))

    threading.Thread(target=_run_fon, daemon=True).start()
    return jsonify({"success": True, "task_id": task_id})


@app.route('/api/download_fon/<job_id>', methods=['GET'])
def download_fon(job_id):
    if not session.get('logged_in'):
        return jsonify({"error": "Unauthorized"}), 401

    zip_path = os.path.join(WORK_DIR, "outputs", f"{job_id}_FON.zip")
    if request.args.get('ready') == '1' and os.path.exists(zip_path):
        return send_file(zip_path, as_attachment=True, download_name=f"{job_id}_FON.zip")

    fon_dir = os.path.join(WORK_DIR, "outputs", job_id)
    if not os.path.exists(fon_dir) or not os.listdir(fon_dir):
        return "No File Output Nodes output data exists for this project.", 404

    with zipfile.ZipFile(zip_path, 'w', zipfile.ZIP_DEFLATED) as zf:
        for root, _, files in os.walk(fon_dir):
            for file in files:
                file_path = os.path.join(root, file)
                arcname = os.path.relpath(file_path, fon_dir)
                zf.write(file_path, arcname)

    return send_file(zip_path, as_attachment=True, download_name=f"{job_id}_FON.zip")


@app.route('/api/download_video/<job_id>', methods=['GET'])
def download_video(job_id):
    if not session.get('logged_in'):
        return jsonify({"error": "Unauthorized"}), 401
    mp4_path = os.path.join(WORK_DIR, "previews", f"{job_id}.mp4")
    if not os.path.exists(mp4_path):
        return "No video has been generated yet.", 404
    return send_file(mp4_path, as_attachment=True, download_name=f"{job_id}.mp4")


@app.route('/api/download_project/<job_id>', methods=['GET'])
def download_project(job_id):
    if not session.get('logged_in'):
        return jsonify({"error": "Unauthorized"}), 401

    with state_lock:
        job = queue_jobs.get(job_id)
        if not job:
            return "Project not found.", 404
        source_zip = job.get("source_zip")
        filepath = job.get("filepath")
        job_name = job.get("name") or (os.path.basename(filepath) if filepath else f"{job_id}.blend")

    if source_zip and os.path.exists(source_zip):
        dl_name = job_name if job_name.lower().endswith('.zip') else os.path.basename(source_zip)
        return send_file(source_zip, as_attachment=True, download_name=dl_name)

    if filepath and os.path.exists(filepath):
        dl_name = job_name if job_name.lower().endswith('.blend') else os.path.basename(filepath)
        return send_file(filepath, as_attachment=True, download_name=dl_name)

    return "Source project file not found on server.", 404


@app.route('/preview/<job_id>.png')
@login_required
def get_preview(job_id):
    safe_jid = secure_filename(job_id)
    path = os.path.join(WORK_DIR, "previews", f"{safe_jid}.png")
    if os.path.exists(path):
        return send_file(path, mimetype='image/png')
    return "", 404


@app.route('/preview/<job_id>/<node_id>.png')
@login_required
def get_node_preview(job_id, node_id):
    safe_jid = secure_filename(job_id)
    safe_nid = secure_filename(node_id)
    path = os.path.join(WORK_DIR, "previews", f"{safe_jid}_node_{safe_nid}.png")
    if os.path.exists(path) and os.path.getsize(path) > 0:
        return send_file(path, mimetype='image/png')

    latest_fr_num = None
    with state_lock:
        job = queue_jobs.get(job_id) or trash_jobs.get(job_id)
        if job:
            latest_fr = _find_latest_done_frame_for_node(job, node_id)
            if latest_fr is not None:
                latest_fr_num = int(latest_fr["frame"])

    if latest_fr_num is not None:
        fr_path = _find_frame_png_path(job_id, latest_fr_num)
        if fr_path and os.path.exists(fr_path):
            return send_file(fr_path, mimetype='image/png')

    fallback = os.path.join(WORK_DIR, "previews", f"{safe_jid}.png")
    if os.path.exists(fallback) and os.path.getsize(fallback) > 0:
        return send_file(fallback, mimetype='image/png')
    return "", 404


def _find_frame_png_path(job_id, fnum):
    safe_jid = secure_filename(str(job_id))
    preview_dir = os.path.join(WORK_DIR, "previews")
    candidates = [
        os.path.join(preview_dir, f"{safe_jid}_{fnum:04d}.png"),
        os.path.join(preview_dir, f"{safe_jid}_{fnum}.png"),
    ]
    with state_lock:
        job = queue_jobs.get(job_id) or trash_jobs.get(job_id)
        if job and not job.get("settings", {}).get("is_animation", True):
            candidates.append(os.path.join(preview_dir, f"{safe_jid}_.png"))

    for path in candidates:
        if os.path.exists(path):
            return path
    return None


def _fon_file_matches_frame(filename, fnum):
    stem = os.path.splitext(os.path.basename(filename))[0]
    m = re.search(r'(\d+)$', stem)
    if m:
        digits = m.group(1)
        if int(digits) == fnum:
            prefix = stem[:m.start()]
            if len(digits) >= 3 or not prefix or prefix[-1] in ('_', '-', '.', ' '):
                return True
        return False
    token_re = re.compile(rf'(?:^|[^0-9])0*{fnum}(?:[^0-9]|$)') if fnum >= 0 else None
    if token_re and f"{abs(fnum):04d}" in stem and token_re.search(stem):
        return True
    return False


def _find_frame_fon_files(job_id, fnum):
    safe_jid = secure_filename(str(job_id))
    fon_dir = os.path.join(WORK_DIR, "outputs", safe_jid)
    if not os.path.isdir(fon_dir):
        return []
    matches = []
    for root, _, files in os.walk(fon_dir):
        for fn in files:
            full = os.path.join(root, fn)
            if _fon_file_matches_frame(fn, fnum):
                arc = os.path.relpath(full, fon_dir)
                matches.append((full, arc))
    matches.sort(key=lambda x: x[1].lower())
    return matches


@app.route('/preview/<job_id>/frame/<frame_str>.png')
@login_required
def get_frame_preview(job_id, frame_str):
    try:
        fnum = int(frame_str)
    except ValueError:
        return "", 404

    path = _find_frame_png_path(job_id, fnum)
    if path:
        return send_file(path, mimetype='image/png')
    return "", 404


@app.route('/api/frame_assets/<job_id>/<frame_str>', methods=['GET'])
@login_required
def get_frame_assets(job_id, frame_str):
    try:
        fnum = int(frame_str)
    except ValueError:
        return jsonify({"error": "Invalid frame"}), 400

    png_path = _find_frame_png_path(job_id, fnum)
    fon_matches = _find_frame_fon_files(job_id, fnum)
    fon_ext = os.path.splitext(fon_matches[0][0])[1].lower() if len(fon_matches) == 1 else ""
    return jsonify({
        "has_png": bool(png_path),
        "fon_count": len(fon_matches),
        "fon_ext": fon_ext,
    })


@app.route('/api/download_frame/<job_id>/<frame_str>', methods=['GET'])
def download_single_frame_png(job_id, frame_str):
    if not session.get('logged_in'):
        return jsonify({"error": "Unauthorized"}), 401
    try:
        fnum = int(frame_str)
    except ValueError:
        return "Invalid frame number.", 400

    path = _find_frame_png_path(job_id, fnum)
    if not path:
        return "Rendered PNG for this frame not found.", 404

    safe_jid = secure_filename(str(job_id))
    return send_file(path, as_attachment=True, download_name=f"{safe_jid}_{fnum:04d}.png")


@app.route('/api/download_frame_fon/<job_id>/<frame_str>', methods=['GET'])
def download_single_frame_fon(job_id, frame_str):
    if not session.get('logged_in'):
        return jsonify({"error": "Unauthorized"}), 401
    try:
        fnum = int(frame_str)
    except ValueError:
        return "Invalid frame number.", 400

    matches = _find_frame_fon_files(job_id, fnum)
    if not matches:
        return "No File Output Node files found for this frame.", 404

    if len(matches) == 1:
        full_path, _ = matches[0]
        return send_file(full_path, as_attachment=True, download_name=os.path.basename(full_path))

    safe_jid = secure_filename(str(job_id))
    zip_name = f"{safe_jid}_frame_{fnum:04d}_FON.zip"
    zip_path = os.path.join(WORK_DIR, "outputs", zip_name)
    tmp_zip = zip_path + ".tmp"
    with zipfile.ZipFile(tmp_zip, 'w', zipfile.ZIP_DEFLATED) as zf:
        for full_path, arcname in matches:
            zf.write(full_path, arcname)
    os.replace(tmp_zip, zip_path)
    return send_file(zip_path, as_attachment=True, download_name=zip_name)


@app.route('/preview/<job_id>/video.mp4')
@login_required
def get_preview_video(job_id):
    req_src = (request.args.get('source') or '').strip().lower()
    vid_info = get_job_preview_video_info(job_id)
    if req_src == 'discord' and vid_info["has_discord"]:
        return send_file(vid_info["discord_path"], mimetype='video/mp4', conditional=True)
    if req_src == 'full' and vid_info["has_full"]:
        return send_file(vid_info["full_path"], mimetype='video/mp4', conditional=True)
    if vid_info["has_full"]:
        return send_file(vid_info["full_path"], mimetype='video/mp4', conditional=True)
    if vid_info["has_discord"]:
        return send_file(vid_info["discord_path"], mimetype='video/mp4', conditional=True)
    return "", 404


@app.route('/api/trash', methods=['GET'])
@login_required
def list_trash():
    with state_lock:
        snapshot = [copy.deepcopy(trash_jobs[jid]) for jid in trash_order if jid in trash_jobs]

    items = []
    total_size = 0
    for j in snapshot:
        sz = compute_job_disk_usage(j)
        total_size += sz
        vid_info = get_job_preview_video_info(j["id"])
        frames_dict = j.get("frames", {})
        done_cnt = sum(1 for fr in frames_dict.values() if fr.get("status") == "done")
        items.append({
            "id": j["id"],
            "name": j.get("name", "Unnamed"),
            "status": j.get("prev_status", j.get("status", "idle")),
            "deleted_at": j.get("deleted_at", 0),
            "renderer": j.get("settings", {}).get("renderer", "Default"),
            "frames_done": done_cnt,
            "frames_total": len(frames_dict),
            "size_bytes": sz,
            "has_video": vid_info["has_any"],
        })

    orphan_bytes, orphan_count = compute_orphan_disk_usage()
    return jsonify({
        "items": items,
        "total_size_bytes": total_size,
        "orphan_bytes": orphan_bytes,
        "orphan_count": orphan_count,
    })


@app.route('/api/trash/restore', methods=['POST'])
@login_required
def restore_trash_job():
    job_id = (request.json or {}).get("id")
    if not job_id:
        return jsonify({"error": "Missing job id"}), 400
    with state_lock:
        job = trash_jobs.get(job_id)
        if not job:
            return jsonify({"error": "Deleted render not found in trash"}), 404
        del trash_jobs[job_id]
        if job_id in trash_order:
            trash_order.remove(job_id)

        prev = job.pop("prev_status", job.get("status", "idle"))
        job.pop("deleted_at", None)
        frames = list(job.get("frames", {}).values())
        if frames and all(fr.get("status") == "done" for fr in frames):
            job["status"] = "done"
        elif prev in ("paused", "queued", "rendering") and frames:
            job["status"] = "paused"
        else:
            job["status"] = "idle"
        update_job_progress_metrics(job)
        queue_jobs[job_id] = job
        if job_id not in queue_order:
            queue_order.append(job_id)

    save_queue_cache()
    return jsonify({"success": True})


@app.route('/api/trash/delete_permanent', methods=['POST'])
@login_required
def delete_trash_permanent():
    job_id = (request.json or {}).get("id")
    if not job_id:
        return jsonify({"error": "Missing job id"}), 400
    with state_lock:
        job = trash_jobs.get(job_id)
        if not job:
            return jsonify({"error": "Deleted render not found in trash"}), 404
        job_snap = copy.deepcopy(job)
        del trash_jobs[job_id]
        if job_id in trash_order:
            trash_order.remove(job_id)

    cleanup_helpers_for_job(job_id)
    freed = purge_job_workfiles(job_snap)
    save_queue_cache()
    return jsonify({"success": True, "freed_bytes": freed})


@app.route('/api/trash/empty', methods=['POST'])
@login_required
def empty_trash():
    with state_lock:
        snaps = [copy.deepcopy(trash_jobs[jid]) for jid in trash_order if jid in trash_jobs]
        trash_jobs.clear()
        trash_order.clear()

    freed = 0
    for j in snaps:
        cleanup_helpers_for_job(j["id"])
        freed += purge_job_workfiles(j, active_only_protection=True)

    freed += purge_orphan_workfiles()
    save_queue_cache()
    return jsonify({"success": True, "purged_jobs": len(snaps), "freed_bytes": freed})


@app.route('/api/folders', methods=['GET'])
@login_required
def api_get_folders():
    with state_lock:
        fl = copy.deepcopy(folders_list)
    return jsonify({
        "folders": fl,
        "folders_version": folders_version,
        "ip_prefs": get_ip_prefs(get_client_ip()),
    })


@app.route('/api/folders/create', methods=['POST'])
@login_required
def api_create_folder():
    global folders_version
    name = str((request.json or {}).get("name", "")).strip()[:48]
    if not name:
        return jsonify({"error": "Please enter a folder name."}), 400

    with state_lock:
        for f in folders_list:
            if f["name"].lower() == name.lower():
                return jsonify({"error": f"Folder '{f['name']}' already exists."}), 400
        fid = "fld_" + uuid.uuid4().hex[:8]
        folder_obj = {"id": fid, "name": name, "created_at": time.time()}
        folders_list.append(folder_obj)
        folders_version += 1
        fl = copy.deepcopy(folders_list)

    save_folders_config()
    return jsonify({"success": True, "folder": folder_obj, "folders": fl, "folders_version": folders_version})


@app.route('/api/folders/delete', methods=['POST'])
@login_required
def api_delete_folder():
    global folders_version
    fid = str((request.json or {}).get("id", "")).strip()
    if not fid:
        return jsonify({"error": "Missing folder id"}), 400

    with state_lock:
        before = len(folders_list)
        folders_list[:] = [f for f in folders_list if f["id"] != fid]
        if len(folders_list) == before:
            return jsonify({"error": "Folder not found"}), 404
        for store in (queue_jobs, trash_jobs):
            for job in store.values():
                if fid in job.get("folders", []):
                    job["folders"] = [x for x in job["folders"] if x != fid]
        for prefs in ip_prefs.values():
            if prefs.get("selected_folder") == fid:
                prefs["selected_folder"] = "all"
        folders_version += 1
        fl = copy.deepcopy(folders_list)

    save_folders_config()
    save_queue_cache()
    return jsonify({"success": True, "folders": fl, "folders_version": folders_version})


@app.route('/api/folders/reorder', methods=['POST'])
@login_required
def api_reorder_folders():
    global folders_version
    new_order = (request.json or {}).get("order", [])
    if not isinstance(new_order, list):
        return jsonify({"error": "Invalid order list"}), 400
    with state_lock:
        by_id = {f["id"]: f for f in folders_list}
        reordered = [by_id[fid] for fid in new_order if fid in by_id]
        for f in folders_list:
            if f["id"] not in new_order:
                reordered.append(f)
        folders_list[:] = reordered
        folders_version += 1
        fl = copy.deepcopy(folders_list)
    save_folders_config()
    return jsonify({"success": True, "folders": fl, "folders_version": folders_version})


@app.route('/api/job_folders', methods=['POST'])
@login_required
def api_job_folders():
    data = request.json or {}
    job_id = data.get("job_id")
    folder_id = data.get("folder_id")
    action = data.get("action", "toggle")

    with state_lock:
        job = queue_jobs.get(job_id)
        if not job:
            return jsonify({"error": "Job not found"}), 404
        valid_ids = {f["id"] for f in folders_list}
        cur = [x for x in job.get("folders", []) if x in valid_ids]

        if action == "set":
            raw_list = data.get("folders", [])
            cur = [str(x) for x in dict.fromkeys(raw_list) if str(x) in valid_ids]
        elif folder_id:
            if folder_id not in valid_ids:
                return jsonify({"error": "Folder not found"}), 404
            if action == "add":
                if folder_id not in cur:
                    cur.append(folder_id)
            elif action == "remove":
                cur = [x for x in cur if x != folder_id]
            else:
                if folder_id in cur:
                    cur.remove(folder_id)
                else:
                    cur.append(folder_id)

        job["folders"] = cur
        updated_folders = list(cur)

    save_queue_cache()
    return jsonify({"success": True, "folders": updated_folders})


@app.route('/api/ip_prefs', methods=['POST'])
@login_required
def api_save_ip_prefs():
    data = request.json or {}
    ip = get_client_ip()
    with state_lock:
        cur = ip_prefs.setdefault(ip, {})
        if "selected_folder" in data:
            sel = str(data["selected_folder"] or "all")
            valid_ids = {f["id"] for f in folders_list}
            cur["selected_folder"] = sel if (sel == "all" or sel in valid_ids) else "all"
        if "sort_mode" in data:
            sm = str(data["sort_mode"] or "normal")
            if sm in ("normal", "upload_time", "name", "status", "engine"):
                cur["sort_mode"] = sm
        if "sort_dir" in data:
            sd = str(data["sort_dir"] or "asc")
            if sd in ("asc", "desc"):
                cur["sort_dir"] = sd
        if "active_only" in data:
            cur["active_only"] = bool(data["active_only"])

    save_folders_config()
    return jsonify({"success": True, "ip_prefs": get_ip_prefs(ip)})


# --- WDSSERVER TKINTER LAUNCHER & BOOTSTRAP ---
_workers_started = False
_flask_srv = None
_flask_thread = None

def start_wds_server(host_bind, port, pin_code, work_dir, blender_dir, helper_port, self_node, allow_explorer, site_name, host_label, accent_color):
    global HOST_BIND, PORT, PIN_CODE, BLENDER_SEARCH_DIR, DEFAULT_HELPER_PORT, ENABLE_SELF_NODE, ALLOW_SERVER_EXPLORER
    global AVAILABLE_BLENDERS, DEFAULT_BLENDER_NAME, DEFAULT_BLENDER_CMD, _workers_started, _flask_srv, _flask_thread
    if _flask_srv is not None:
        return
    HOST_BIND = host_bind
    PORT = int(port)
    PIN_CODE = str(pin_code)
    BLENDER_SEARCH_DIR = blender_dir
    DEFAULT_HELPER_PORT = int(helper_port)
    ENABLE_SELF_NODE = bool(self_node)
    ALLOW_SERVER_EXPLORER = bool(allow_explorer)

    AVAILABLE_BLENDERS = get_installed_blenders(BLENDER_SEARCH_DIR)
    DEFAULT_BLENDER_NAME = list(AVAILABLE_BLENDERS.keys())[0] if AVAILABLE_BLENDERS else "System Default"
    DEFAULT_BLENDER_CMD = list(AVAILABLE_BLENDERS.values())[0] if AVAILABLE_BLENDERS else "blender"

    init_work_dir(work_dir)
    psutil.cpu_percent()
    load_plugins_from_dir()
    load_server_settings({
        "pin_code": PIN_CODE,
        "site_name": site_name,
        "host_label": host_label,
        "accent_color": accent_color,
        "default_helper_port": DEFAULT_HELPER_PORT,
        "allow_server_explorer": ALLOW_SERVER_EXPLORER,
    })
    load_folders_config()
    load_nodes_config()
    if "self" in nodes_registry:
        nodes_registry["self"]["enabled"] = ENABLE_SELF_NODE
        nodes_registry["self"]["blenders"] = AVAILABLE_BLENDERS
    load_queue_cache()

    if not _workers_started:
        threading.Thread(target=node_monitor_worker, daemon=True).start()
        threading.Thread(target=render_worker, daemon=True).start()
        _workers_started = True

    _flask_srv = make_server(HOST_BIND, PORT, app, threaded=True)
    _flask_thread = threading.Thread(target=_flask_srv.serve_forever, daemon=True)
    _flask_thread.start()
    print(f"[WDSServer] Online at http://{HOST_BIND}:{PORT} (Workdir: {WORK_DIR}, Blenders: {len(AVAILABLE_BLENDERS)}, Plugins: {len(loaded_plugins)})")


def stop_wds_server():
    global _flask_srv, _flask_thread
    if _flask_srv is not None:
        try:
            _flask_srv.shutdown()
            _flask_srv.server_close()
        except Exception:
            pass
        _flask_srv = None
        _flask_thread = None
        print("[WDSServer] Server stopped.")


def apply_launcher_live_settings(host_bind, port, pin_code, work_dir, blender_dir, helper_port, self_node, allow_explorer, site_name, host_label, accent_color):
    global HOST_BIND, PORT, PIN_CODE, BLENDER_SEARCH_DIR, DEFAULT_HELPER_PORT, ENABLE_SELF_NODE, ALLOW_SERVER_EXPLORER
    global AVAILABLE_BLENDERS, DEFAULT_BLENDER_NAME, DEFAULT_BLENDER_CMD, server_settings_version
    global _flask_srv, _flask_thread

    try:
        new_port = int(str(port).strip())
        if not (1 <= new_port <= 65535):
            new_port = PORT
    except (TypeError, ValueError):
        new_port = PORT

    try:
        new_helper_port = max(1, min(65535, int(str(helper_port).strip())))
    except (TypeError, ValueError):
        new_helper_port = DEFAULT_HELPER_PORT

    PIN_CODE = str(pin_code)
    ALLOW_SERVER_EXPLORER = bool(allow_explorer)
    DEFAULT_HELPER_PORT = new_helper_port
    ENABLE_SELF_NODE = bool(self_node)

    bdir_clean = (blender_dir or "").strip()
    if bdir_clean != BLENDER_SEARCH_DIR:
        BLENDER_SEARCH_DIR = bdir_clean
        AVAILABLE_BLENDERS = get_installed_blenders(BLENDER_SEARCH_DIR)
        DEFAULT_BLENDER_NAME = list(AVAILABLE_BLENDERS.keys())[0] if AVAILABLE_BLENDERS else "System Default"
        DEFAULT_BLENDER_CMD = list(AVAILABLE_BLENDERS.values())[0] if AVAILABLE_BLENDERS else "blender"
        with state_lock:
            if "self" in nodes_registry:
                nodes_registry["self"]["blenders"] = AVAILABLE_BLENDERS

    wdir_clean = (work_dir or "").strip()
    if wdir_clean:
        new_wdir = os.path.abspath(wdir_clean)
        if new_wdir != WORK_DIR:
            init_work_dir(new_wdir)
            if not is_rendering:
                load_folders_config()
                load_nodes_config()
                if "self" in nodes_registry:
                    nodes_registry["self"]["enabled"] = ENABLE_SELF_NODE
                    nodes_registry["self"]["blenders"] = AVAILABLE_BLENDERS
                load_queue_cache()
            print(f"[WDSServer] Switched Workfiles Directory live to: {WORK_DIR}")

    prev_self_enabled = True
    with state_lock:
        server_settings["pin_code"] = PIN_CODE
        server_settings["site_name"] = site_name
        server_settings["host_label"] = host_label
        server_settings["accent_color"] = accent_color
        server_settings["default_helper_port"] = DEFAULT_HELPER_PORT
        server_settings["allow_server_explorer"] = ALLOW_SERVER_EXPLORER
        if server_settings.get("blender_name") not in AVAILABLE_BLENDERS:
            server_settings["blender_name"] = DEFAULT_BLENDER_NAME
        _apply_server_settings_globals()
        server_settings_version += 1

        self_obj = nodes_registry.get("self")
        if self_obj is not None:
            prev_self_enabled = bool(self_obj.get("enabled", True))
            self_obj["enabled"] = ENABLE_SELF_NODE
            self_obj["stop_after_frame"] = False
            if ENABLE_SELF_NODE:
                self_obj["force_stopped"] = False
                for job in queue_jobs.values():
                    if "self" in job.get("excluded_nodes", []):
                        job["excluded_nodes"].remove("self")
                    if "self" in job.get("node_states", {}):
                        ns = job["node_states"]["self"]
                        if ns["status"] in ("disabled", "excluded"):
                            ns["status"] = "idle"
            else:
                for job in queue_jobs.values():
                    if "self" in job.get("node_states", {}):
                        ns = job["node_states"]["self"]
                        if ns["status"] in ("idle", "rendering"):
                            ns["status"] = "disabled"

    if prev_self_enabled and not ENABLE_SELF_NODE:
        abort_node_current_frame("self", new_status="disabled")

    save_server_settings()
    save_nodes_config()
    render_worker_wakeup.set()

    if _flask_srv is not None and (host_bind != HOST_BIND or new_port != PORT):
        old_bind, old_port = HOST_BIND, PORT
        stop_wds_server()
        try:
            HOST_BIND = host_bind
            PORT = new_port
            _flask_srv = make_server(HOST_BIND, PORT, app, threaded=True)
            _flask_thread = threading.Thread(target=_flask_srv.serve_forever, daemon=True)
            _flask_thread.start()
            print(f"[WDSServer] Rebound live to http://{HOST_BIND}:{PORT}")
        except Exception as exc:
            print(f"[WDSServer] Live rebind failed ({exc}); restoring http://{old_bind}:{old_port}")
            HOST_BIND, PORT = old_bind, old_port
            _flask_srv = make_server(HOST_BIND, PORT, app, threaded=True)
            _flask_thread = threading.Thread(target=_flask_srv.serve_forever, daemon=True)
            _flask_thread.start()


def run_launcher_gui():
    import tkinter as tk
    from tkinter import filedialog, font as tkfont

    BG_MAIN, BG_HEADER, BG_CARD, BG_INPUT = "#111113", "#131316", "#1c1c1f", "#131316"
    BG_CONSOLE, BG_DASH_BAR, BORDER_SUBTLE = "#0e0e11", "#18181b", "#27272a"
    TEXT_PRIMARY, TEXT_BODY, TEXT_MUTED, TEXT_DIM = "#f4f4f5", "#e4e4e7", "#a1a1aa", "#71717a"
    EMERALD_TEXT, AMBER_TEXT, ACCENT_CYAN, ROSE, ROSE_HOVER = "#34d399", "#fbbf24", "#22d3ee", "#e11d48", "#be123c"

    ACCENT_THEMES = {
        "blue": {"label": "Blue", "base": "#3b82f6", "hover": "#2563eb", "light": "#60a5fa", "lighter": "#93c5fd", "soft": "#172554", "grad_a": "#2563eb", "grad_b": "#38bdf8"},
        "cyan": {"label": "Cyan", "base": "#06b6d4", "hover": "#0891b2", "light": "#22d3ee", "lighter": "#67e8f9", "soft": "#083344", "grad_a": "#0891b2", "grad_b": "#38bdf8"},
        "emerald": {"label": "Emerald", "base": "#10b981", "hover": "#059669", "light": "#34d399", "lighter": "#6ee7b7", "soft": "#064e3b", "grad_a": "#059669", "grad_b": "#34d399"},
        "purple": {"label": "Purple", "base": "#a855f7", "hover": "#9333ea", "light": "#c084fc", "lighter": "#d8b4fe", "soft": "#3b0764", "grad_a": "#7e22ce", "grad_b": "#c084fc"},
        "amber": {"label": "Amber", "base": "#f59e0b", "hover": "#d97706", "light": "#fbbf24", "lighter": "#fcd34d", "soft": "#451a03", "grad_a": "#d97706", "grad_b": "#fbbf24"},
        "rose": {"label": "Rose", "base": "#f43f5e", "hover": "#e11d48", "light": "#fb7185", "lighter": "#fda4af", "soft": "#4c0519", "grad_a": "#e11d48", "grad_b": "#fb7185"},
    }
    BIND_MODES = {"LAN + Local (All Devices)": "0.0.0.0", "Local PC Only": "127.0.0.1"}

    if platform.system() == "Windows":
        try:
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("wds.render.server")
        except Exception:
            pass

    def get_ip():
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect(("8.8.8.8", 80))
            ip = s.getsockname()[0]
            s.close()
            return ip
        except Exception:
            return "127.0.0.1"

    def hex_rgb(h):
        return (int(h[1:3], 16), int(h[3:5], 16), int(h[5:7], 16))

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

    class _StreamPipe:
        def __init__(self, q_out, orig):
            self.q_out, self.orig = q_out, orig
        def write(self, txt):
            if txt:
                self.q_out.put(txt)
            if self.orig:
                try:
                    self.orig.write(txt)
                except Exception:
                    pass
        def flush(self):
            if self.orig:
                try:
                    self.orig.flush()
                except Exception:
                    pass

    class WDSServerGUI(tk.Tk):
        def __init__(self):
            super().__init__()
            self.title("WDSServer")
            self.configure(bg=BG_MAIN)
            fams = set(tkfont.families())
            self.ui_font = next((f for f in ("Plus Jakarta Sans", "Segoe UI", "Inter", "Ubuntu") if f in fams), "Arial")
            self.mono_font = next((f for f in ("JetBrains Mono", "Cascadia Mono", "Consolas", "DejaVu Sans Mono") if f in fams), "Courier")

            self.server_running = False
            self.show_pin = False
            self.plugins_expanded = False
            self.lan_ip = get_ip()
            self._logo_img = self._icon_64 = self._icon_32 = None
            self._entry_wraps, self._dropdown_menus, self._swatch_frames = [], [], {}
            self._log_q = queue.Queue()
            self._live_apply_after_id = None
            self._plugin_save_after_id = None

            cfg = self._load_launcher_cfg()
            self.var_bind_label = tk.StringVar(value=cfg.get("bind_label", "LAN + Local (All Devices)"))
            self.var_port = tk.StringVar(value=str(cfg.get("port", 9000)))
            self.var_pin = tk.StringVar(value=str(cfg.get("pin", "4321")))
            self.var_site_name = tk.StringVar(value=cfg.get("site_name", "WDSRender"))
            self.var_host_label = tk.StringVar(value=cfg.get("host_label", "Self / DAEPC-2"))
            self.var_accent = tk.StringVar(value=cfg.get("accent_color", "blue"))
            self.var_workdir = tk.StringVar(value=cfg.get("work_dir", WORK_DIR))
            self.var_blender_dir = tk.StringVar(value=cfg.get("blender_dir", BLENDER_SEARCH_DIR))
            self.var_helper_port = tk.StringVar(value=str(cfg.get("helper_port", 9001)))
            self.var_self_node = tk.BooleanVar(value=bool(cfg.get("self_node", True)))
            self.var_server_explorer = tk.BooleanVar(value=bool(cfg.get("server_explorer", False)))

            load_plugins_from_dir()
            self.plugin_vars = {}
            self._sync_plugin_vars()
            self.var_selected_plugin = tk.StringVar(value=next(iter(loaded_plugins.keys()), "None"))

            self._build_ui()
            self._apply_accent_theme(self.var_accent.get() if self.var_accent.get() in ACCENT_THEMES else "blue")
            self._update_url()
            self._update_plugins_summary()
            self._refresh_blenders(refit=False)

            self.var_bind_label.trace_add("write", lambda *_: (self._update_url(), self._on_launcher_setting_changed(immediate=True)))
            self.var_port.trace_add("write", lambda *_: (self._update_url(), self._on_launcher_setting_changed(immediate=False)))
            self.var_blender_dir.trace_add("write", lambda *_: (self._refresh_blenders(refit=True), self._on_launcher_setting_changed(immediate=False)))
            for _v in (self.var_pin, self.var_site_name, self.var_host_label, self.var_workdir, self.var_helper_port):
                _v.trace_add("write", lambda *_: self._on_launcher_setting_changed(immediate=False))
            for _v in (self.var_self_node, self.var_server_explorer):
                _v.trace_add("write", lambda *_: self._on_launcher_setting_changed(immediate=True))

            sys.stdout = _StreamPipe(self._log_q, sys.__stdout__)
            sys.stderr = _StreamPipe(self._log_q, sys.__stderr__)
            self.after(100, self._drain_logs)
            self.protocol("WM_DELETE_WINDOW", self._on_close)
            self._fit_window()

        def _load_launcher_cfg(self):
            if os.path.exists(LAUNCHER_CFG_FILE):
                try:
                    with open(LAUNCHER_CFG_FILE, "r", encoding="utf-8") as f:
                        return json.load(f)
                except Exception:
                    pass
            return {}

        def _save_launcher_cfg(self):
            cfg = {
                "bind_label": self.var_bind_label.get(),
                "port": self.var_port.get().strip() or "9000",
                "pin": self.var_pin.get(),
                "site_name": self.var_site_name.get().strip() or "WDSRender",
                "host_label": self.var_host_label.get().strip() or "Self / DAEPC-2",
                "accent_color": self.var_accent.get(),
                "work_dir": self.var_workdir.get().strip() or "./workfiles",
                "blender_dir": self.var_blender_dir.get().strip(),
                "helper_port": self.var_helper_port.get().strip() or "9001",
                "self_node": bool(self.var_self_node.get()),
                "server_explorer": bool(self.var_server_explorer.get()),
            }
            try:
                with open(LAUNCHER_CFG_FILE, "w", encoding="utf-8") as f:
                    json.dump(cfg, f, indent=2)
            except Exception:
                pass
            self._push_plugin_vars_to_backend()
            save_plugins_config()

        def _sync_plugin_vars(self):
            self.plugin_vars.clear()
            for fname, data in loaded_plugins.items():
                pvars = {}
                for p in data["info"].get("params", []):
                    pk = p.get("key")
                    if not pk:
                        continue
                    val = data["params"].get(pk, p.get("default", ""))
                    if p.get("type") == "bool":
                        pv = tk.BooleanVar(value=bool(val))
                        pv.trace_add("write", lambda *_: self._on_plugin_changed(immediate=True))
                    else:
                        pv = tk.StringVar(value=str(val))
                        pv.trace_add("write", lambda *_: self._on_plugin_changed(immediate=False))
                    pvars[pk] = pv
                ev = tk.BooleanVar(value=data["enabled"])
                ev.trace_add("write", lambda *_: (self._update_plugins_summary(), self._on_plugin_changed(immediate=True)))
                self.plugin_vars[fname] = {"enabled": ev, "params": pvars}

        def _push_plugin_vars_to_backend(self):
            for fname, av in self.plugin_vars.items():
                if fname not in loaded_plugins:
                    continue
                loaded_plugins[fname]["enabled"] = bool(av["enabled"].get())
                for p in loaded_plugins[fname]["info"].get("params", []):
                    pk = p.get("key")
                    if pk and pk in av["params"]:
                        raw = av["params"][pk].get()
                        if p.get("type") == "num":
                            try:
                                raw = float(raw)
                            except ValueError:
                                pass
                        loaded_plugins[fname]["params"][pk] = raw

        def _fit_window(self):
            self.update_idletasks()
            w, h = self.winfo_reqwidth(), self.winfo_reqheight()
            self.minsize(w, h)
            self.geometry(f"{w}x{h}")

        def _render_logo(self, size=42, ga="#2563eb", gb="#38bdf8", trans=False):
            img = tk.PhotoImage(width=size, height=size)
            bg_c, c_a, c_b, ink = hex_rgb(BG_HEADER), hex_rgb(ga), hex_rgb(gb), hex_rgb("#131316")
            cx = cy = (size - 1) / 2.0
            hb, br = (size - 1.5) / 2.0, size * 0.14
            hc, cr, cs = size * 0.205, size * 0.045, size * 0.022
            hk, kr, ks = size * 0.095, size * 0.032, size * 0.021
            poffs, pin, pout, pr = (-size * 0.112, -size * 0.0375, size * 0.0375, size * 0.112), hc, size * 0.285, size * 0.017
            rows, tpix = [], []
            for py in range(size):
                rh = []
                for px in range(size):
                    ab = max(0.0, min(1.0, 0.5 - sd_rbox(px, py, cx, cy, hb, hb, br)))
                    if trans and ab < 0.35:
                        rh.append(BG_HEADER); tpix.append((px, py)); continue
                    if ab <= 0.0:
                        rh.append(BG_HEADER); continue
                    fill = rgb_lerp(c_a, c_b, ((px / max(1, size - 1)) * 0.55) + ((1.0 - py / max(1, size - 1)) * 0.45))
                    di = min(abs(sd_rbox(px, py, cx, cy, hc, hc, cr)) - cs, abs(sd_rbox(px, py, cx, cy, hk, hk, kr)) - ks)
                    for o in poffs:
                        di = min(di, sd_seg(px, py, cx + o, cy - pin, cx + o, cy - pout) - pr, sd_seg(px, py, cx + o, cy + pin, cx + o, cy + pout) - pr, sd_seg(px, py, cx - pin, cy + o, cx - pout, cy + o) - pr, sd_seg(px, py, cx + pin, cy + o, cx + pout, cy + o) - pr)
                    bp = rgb_lerp(fill, ink, max(0.0, min(1.0, 0.5 - di)))
                    fr = bp if trans else rgb_lerp(bg_c, bp, ab)
                    rh.append(f"#{int(round(fr[0])):02x}{int(round(fr[1])):02x}{int(round(fr[2])):02x}")
                rows.append("{" + " ".join(rh) + "}")
            img.put(" ".join(rows))
            for px, py in tpix:
                img.transparency_set(px, py, True)
            return img

        def _card(self, parent, title, color=TEXT_MUTED, badge=None, expand=False):
            c = tk.Frame(parent, bg=BG_CARD, highlightbackground=BORDER_SUBTLE, highlightthickness=1, padx=12, pady=8)
            c.pack(fill="both" if expand else "x", expand=expand, pady=(0, 7))
            top = tk.Frame(c, bg=BG_CARD); top.pack(fill="x", pady=(0, 5))
            lt = tk.Label(top, text=title.upper(), font=(self.ui_font, 8, "bold"), fg=color, bg=BG_CARD); lt.pack(side="left")
            if badge:
                tk.Label(top, text=badge, font=(self.mono_font, 7), fg=TEXT_DIM, bg=BG_CARD).pack(side="right")
            return c, lt

        def _entry(self, parent, var, w=12, show=None):
            wrap = tk.Frame(parent, bg=BG_INPUT, highlightbackground=BORDER_SUBTLE, highlightthickness=1)
            ent = tk.Entry(wrap, textvariable=var, width=w, show=show or "", bg=BG_INPUT, fg=TEXT_PRIMARY, insertbackground="#60a5fa", relief="flat", bd=0, font=(self.mono_font, 9))
            ent.pack(fill="x", expand=True, padx=7, pady=4)
            self._entry_wraps.append((wrap, ent))
            ent.bind("<FocusIn>", lambda _: wrap.config(highlightbackground=ACCENT_THEMES[self.var_accent.get()]["base"]))
            ent.bind("<FocusOut>", lambda _: wrap.config(highlightbackground=BORDER_SUBTLE))
            return wrap, ent

        def _dropdown(self, parent, var, opts, w=22, fobj=None, on_sel=None):
            wrap = tk.Frame(parent, bg=BG_INPUT, highlightbackground=BORDER_SUBTLE, highlightthickness=1)
            mb = tk.Menubutton(wrap, textvariable=var, width=w, bg=BG_INPUT, fg=TEXT_PRIMARY, activebackground="#27272a", activeforeground=TEXT_PRIMARY, relief="flat", bd=0, anchor="w", cursor="hand2", font=fobj or (self.ui_font, 9, "bold"), padx=7, pady=3, indicatoron=False)
            mb.pack(side="left", fill="x", expand=True)
            arr = tk.Label(wrap, text="▾", bg=BG_INPUT, fg=TEXT_MUTED, font=(self.ui_font, 9), padx=5, cursor="hand2"); arr.pack(side="right")
            menu = tk.Menu(mb, tearoff=0, bg="#18181b", fg=TEXT_BODY, activebackground="#2563eb", activeforeground=TEXT_PRIMARY, bd=1, relief="flat", font=fobj or (self.ui_font, 9))
            def _set_opts(new_opts):
                menu.delete(0, "end")
                for o in new_opts:
                    menu.add_command(label=o, command=lambda v=o: (var.set(v), on_sel(v) if on_sel else None))
            _set_opts(opts)
            mb.config(menu=menu)
            arr.bind("<Button-1>", lambda e: menu.post(wrap.winfo_rootx(), wrap.winfo_rooty() + wrap.winfo_height()))
            self._dropdown_menus.append(menu)
            wrap._set_opts = _set_opts
            return wrap

        def _btn(self, parent, text, cmd, bg="#27272a", fg=TEXT_BODY, hbg="#3f3f46", fs=8, px=9, py=3):
            b = tk.Button(parent, text=text, command=cmd, bg=bg, fg=fg, activebackground=hbg, activeforeground=TEXT_PRIMARY, relief="flat", bd=0, cursor="hand2", font=(self.ui_font, fs, "bold"), padx=px, pady=py)
            b._base_bg, b._hover_bg = bg, hbg
            b.bind("<Enter>", lambda _: b.config(bg=b._hover_bg))
            b.bind("<Leave>", lambda _: b.config(bg=b._base_bg))
            return b

        def _build_ui(self):
            hdr = tk.Frame(self, bg=BG_HEADER, padx=16, pady=10); hdr.pack(fill="x")
            tk.Frame(self, bg=BORDER_SUBTLE, height=1).pack(fill="x")
            self._logo_img = self._render_logo(42)
            self._logo_lbl = tk.Label(hdr, image=self._logo_img, bg=BG_HEADER, bd=0); self._logo_lbl.pack(side="left", padx=(0, 12))
            tc = tk.Frame(hdr, bg=BG_HEADER); tc.pack(side="left", fill="x", expand=True)
            rt = tk.Frame(tc, bg=BG_HEADER); rt.pack(anchor="w")
            tk.Label(rt, text="WDSServer", font=(self.ui_font, 15, "bold"), fg=TEXT_PRIMARY, bg=BG_HEADER).pack(side="left")
            tk.Label(tc, text=f"Local IP: {self.lan_ip}  |  Master Coordinator", font=(self.mono_font, 8), fg=TEXT_MUTED, bg=BG_HEADER).pack(anchor="w", pady=(1, 0))

            body = tk.Frame(self, bg=BG_MAIN, padx=14, pady=10); body.pack(fill="both", expand=True)

            # Card 1: Network & Access
            c1, self.c1_title = self._card(body, "Network & Access Control", TEXT_MUTED)
            g1 = tk.Frame(c1, bg=BG_CARD); g1.pack(fill="x")
            g1.columnconfigure(0, weight=4); g1.columnconfigure(1, weight=1); g1.columnconfigure(2, weight=3)
            tk.Label(g1, text="Network Access", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).grid(row=0, column=0, sticky="w", pady=(0, 2))
            self._dropdown(g1, self.var_bind_label, list(BIND_MODES.keys()), 22).grid(row=1, column=0, sticky="ew", padx=(0, 8))
            tk.Label(g1, text="Port", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).grid(row=0, column=1, sticky="w", pady=(0, 2))
            self._entry(g1, self.var_port, 7)[0].grid(row=1, column=1, sticky="ew", padx=(0, 8))
            tk.Label(g1, text="Access PIN", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).grid(row=0, column=2, sticky="w", pady=(0, 2))
            pr = tk.Frame(g1, bg=BG_CARD); pr.grid(row=1, column=2, sticky="ew")
            pw, self.pin_ent = self._entry(pr, self.var_pin, 9, show="•"); pw.pack(side="left", fill="x", expand=True)
            self.btn_pin = self._btn(pr, "Show", self._toggle_pin, px=8, py=4); self.btn_pin.pack(side="left", padx=(5, 0))

            # Card 2: Branding & Appearance
            c2, _ = self._card(body, "Branding & Appearance", TEXT_MUTED, "Locked on server")
            bg = tk.Frame(c2, bg=BG_CARD); bg.pack(fill="x")
            bg.columnconfigure(0, weight=1); bg.columnconfigure(1, weight=1)
            tk.Label(bg, text="Dashboard Title", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).grid(row=0, column=0, sticky="w", pady=(0, 2))
            self._entry(bg, self.var_site_name, 15)[0].grid(row=1, column=0, sticky="ew", padx=(0, 8))
            tk.Label(bg, text="Host Display Name", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).grid(row=0, column=1, sticky="w", pady=(0, 2))
            self._entry(bg, self.var_host_label, 16)[0].grid(row=1, column=1, sticky="ew", padx=(0, 10))
            self.lbl_accent = tk.Label(bg, text="Accent Color", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD)
            self.lbl_accent.grid(row=0, column=2, sticky="w", pady=(0, 2))
            sr = tk.Frame(bg, bg=BG_CARD); sr.grid(row=1, column=2, sticky="w")
            for k, th in ACCENT_THEMES.items():
                out = tk.Frame(sr, bg=BG_CARD, highlightbackground=BORDER_SUBTLE, highlightthickness=1, padx=2, pady=2, cursor="hand2")
                out.pack(side="left", padx=(0, 4))
                dot = tk.Frame(out, bg=th["base"], width=16, height=16, cursor="hand2"); dot.pack(); dot.pack_propagate(False)
                out.bind("<Button-1>", lambda _, key=k: self._apply_accent_theme(key))
                dot.bind("<Button-1>", lambda _, key=k: self._apply_accent_theme(key))
                self._swatch_frames[k] = out

            # Card 3: Host Paths & Detected Blenders
            c3, _ = self._card(body, "Host Paths & Startup Options", TEXT_MUTED, "Server-only")
            pg = tk.Frame(c3, bg=BG_CARD); pg.pack(fill="x", pady=(0, 6))
            pg.columnconfigure(0, weight=1); pg.columnconfigure(1, weight=1)
            tk.Label(pg, text="Workfiles Directory", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).grid(row=0, column=0, sticky="w", pady=(0, 2))
            wr = tk.Frame(pg, bg=BG_CARD); wr.grid(row=1, column=0, sticky="ew", padx=(0, 8))
            self._entry(wr, self.var_workdir, 18)[0].pack(side="left", fill="x", expand=True)
            self._btn(wr, "...", lambda: self._browse(self.var_workdir), px=8, py=4).pack(side="left", padx=(4, 0))
            tk.Label(pg, text="Blender Directory", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).grid(row=0, column=1, sticky="w", pady=(0, 2))
            br = tk.Frame(pg, bg=BG_CARD); br.grid(row=1, column=1, sticky="ew")
            self._entry(br, self.var_blender_dir, 28)[0].pack(side="left", fill="x", expand=True)
            self._btn(br, "...", lambda: self._browse(self.var_blender_dir), px=8, py=4).pack(side="left", padx=(4, 0))

            bh = tk.Frame(c3, bg=BG_CARD); bh.pack(fill="x", pady=(0, 2))
            tk.Label(bh, text="Detected Blenders", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).pack(side="left")
            self.lbl_bl_cnt = tk.Label(bh, text="0 found", font=(self.mono_font, 7), fg=TEXT_DIM, bg=BG_CARD); self.lbl_bl_cnt.pack(side="right")
            blw = tk.Frame(c3, bg=BG_INPUT, highlightbackground=BORDER_SUBTLE, highlightthickness=1, padx=8, pady=4); blw.pack(fill="x", pady=(0, 6))
            self.bl_scroll = tk.Scrollbar(blw, orient="vertical")
            self.bl_list = tk.Text(blw, width=48, height=2, bg=BG_INPUT, fg=TEXT_BODY, relief="flat", bd=0, highlightthickness=0, exportselection=False, cursor="arrow", wrap="none", yscrollcommand=self.bl_scroll.set)
            self.bl_scroll.config(command=self.bl_list.yview); self.bl_list.pack(side="left", fill="x", expand=True)
            self.bl_list.tag_configure("dot", foreground=TEXT_MUTED, font=(self.ui_font, 8))
            self.bl_list.tag_configure("name", foreground=TEXT_PRIMARY, font=(self.ui_font, 8, "bold"))
            self.bl_list.tag_configure("path", foreground=TEXT_DIM, font=(self.mono_font, 8))
            self.bl_list.tag_configure("none", foreground=AMBER_TEXT, font=(self.mono_font, 8))

            orow = tk.Frame(c3, bg=BG_CARD); orow.pack(fill="x")
            tk.Label(orow, text="Default Helper Port:", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).pack(side="left", padx=(0, 4))
            self._entry(orow, self.var_helper_port, 5)[0].pack(side="left", padx=(0, 12))
            for txt, v in (("Local 'Self' Node", self.var_self_node), ("Allow Server File Explorer", self.var_server_explorer)):
                tk.Checkbutton(orow, text=txt, variable=v, bg=BG_CARD, fg=TEXT_BODY, activebackground=BG_CARD, activeforeground=TEXT_PRIMARY, selectcolor=BG_INPUT, font=(self.ui_font, 8), highlightthickness=0, bd=0, cursor="hand2").pack(side="left", padx=(0, 10))

            # Card 4: Collapsible Plugins
            self.acard = tk.Frame(body, bg=BG_CARD, highlightbackground=BORDER_SUBTLE, highlightthickness=1, padx=12, pady=7)
            self.acard.pack(fill="x", pady=(0, 7))
            ah = tk.Frame(self.acard, bg=BG_CARD, cursor="hand2"); ah.pack(fill="x")
            self.lbl_achev = tk.Label(ah, text="▸", font=(self.ui_font, 9, "bold"), fg=TEXT_MUTED, bg=BG_CARD, cursor="hand2"); self.lbl_achev.pack(side="left", padx=(0, 6))
            at = tk.Label(ah, text="LOADED PLUGINS", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD, cursor="hand2"); at.pack(side="left")
            self.lbl_asum = tk.Label(ah, text="", font=(self.mono_font, 8), fg=TEXT_MUTED, bg=BG_CARD, cursor="hand2"); self.lbl_asum.pack(side="left", padx=(10, 0))
            ad = tk.Label(ah, text="./plugins/*.py  ▾", font=(self.mono_font, 7), fg=TEXT_DIM, bg=BG_CARD, cursor="hand2"); ad.pack(side="right")
            for w in (ah, self.lbl_achev, at, self.lbl_asum, ad):
                w.bind("<Button-1>", lambda _: self._toggle_plugins())

            self.abody = tk.Frame(self.acard, bg=BG_CARD)
            srow = tk.Frame(self.abody, bg=BG_CARD); srow.pack(fill="x", pady=(0, 6))
            tk.Label(srow, text="Plugin:", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD).pack(side="left", padx=(0, 6))
            self.plugin_dd = self._dropdown(srow, self.var_selected_plugin, list(loaded_plugins.keys()) or ["None"], 20, (self.mono_font, 9, "bold"), lambda _: self._render_plugin_params())
            self.plugin_dd.pack(side="left")
            self.chk_aen = tk.Checkbutton(srow, text="Enabled", bg=BG_CARD, fg=TEXT_BODY, activebackground=BG_CARD, activeforeground=TEXT_PRIMARY, selectcolor=BG_INPUT, font=(self.ui_font, 8, "bold"), highlightthickness=0, bd=0, cursor="hand2", command=self._update_plugins_summary)
            self.chk_aen.pack(side="left", padx=(10, 0))
            self._btn(srow, "Open Folder", self._open_plugins_dir, px=8, py=3).pack(side="right", padx=(5, 0))
            self._btn(srow, "↻ Reload", self._reload_plugins, px=8, py=3).pack(side="right")
            self.apbox = tk.Frame(self.abody, bg=BG_INPUT, highlightbackground=BORDER_SUBTLE, highlightthickness=1, padx=10, pady=7); self.apbox.pack(fill="x")
            self._render_plugin_params()

            # Card 5: Server Control & Console
            c5, _ = self._card(body, "Server Control & Console", TEXT_MUTED, expand=True)
            crow = tk.Frame(c5, bg=BG_CARD); crow.pack(fill="x", pady=(0, 6))
            self.btn_start = tk.Button(crow, text="▶  START SERVER", command=self._toggle_server, bg="#2563eb", fg=TEXT_PRIMARY, activebackground="#3b82f6", activeforeground=TEXT_PRIMARY, relief="flat", bd=0, cursor="hand2", font=(self.ui_font, 9, "bold"), padx=16, pady=6)
            self.btn_start.pack(side="left")
            self.lbl_hint = tk.Label(crow, text="Stopped — Ready to launch", font=(self.mono_font, 8), fg=TEXT_DIM, bg=BG_CARD); self.lbl_hint.pack(side="left", padx=(10, 0))
            cw = tk.Frame(c5, bg=BG_CONSOLE, highlightbackground=BORDER_SUBTLE, highlightthickness=1, padx=8, pady=5); cw.pack(fill="both", expand=True)
            self.console = tk.Text(cw, height=4, width=60, bg=BG_CONSOLE, fg=TEXT_BODY, insertbackground=TEXT_BODY, relief="flat", bd=0, font=(self.mono_font, 8), wrap="word", state="disabled")
            self.console.pack(fill="both", expand=True)

            # Bottom Web Dashboard Bar
            self.dbar = tk.Frame(body, bg=BG_DASH_BAR, highlightbackground=BORDER_SUBTLE, highlightthickness=1, padx=12, pady=8); self.dbar.pack(fill="x")
            ld = tk.Frame(self.dbar, bg=BG_DASH_BAR); ld.pack(side="left", fill="x", expand=True)
            self.lbl_dbadge = tk.Label(ld, text="WEB DASHBOARD", font=(self.ui_font, 8, "bold"), fg=TEXT_MUTED, bg=BG_CARD, padx=7, pady=2); self.lbl_dbadge.pack(side="left", padx=(0, 10))
            self.lbl_url = tk.Label(ld, text="http://127.0.0.1:9000", font=(self.mono_font, 10, "bold", "underline"), fg=TEXT_PRIMARY, bg=BG_DASH_BAR, cursor="hand2"); self.lbl_url.pack(side="left")
            self.lbl_url.bind("<Button-1>", lambda _: self._open_dash())
            self.btn_open = self._btn(self.dbar, "Open ↗", self._open_dash, "#2563eb", TEXT_PRIMARY, "#3b82f6", px=11, py=4); self.btn_open.pack(side="right", padx=(6, 0))
            self._btn(self.dbar, "Copy", self._copy_url, px=10, py=4).pack(side="right")

        def _refresh_blenders(self, refit=True):
            bdir = self.var_blender_dir.get().strip()
            bl = list(get_installed_blenders(bdir).items())
            if bl and bl[0][0] == "Blender (Not Found)":
                bl = []
            self.lbl_bl_cnt.config(text=f"{len(bl)} found")
            self.bl_list.config(state="normal"); self.bl_list.delete("1.0", "end")
            if not bl:
                self.bl_list.config(height=1); self.bl_list.insert("end", "No Blender installations found in directory.", "none"); self.bl_scroll.pack_forget()
            else:
                self.bl_list.config(height=min(3, len(bl)))
                for i, (n, p) in enumerate(bl):
                    if i > 0: self.bl_list.insert("end", "\n")
                    try:
                        dp = os.path.relpath(p, bdir) if bdir and os.path.isdir(bdir) else p
                        if dp.startswith(".."): dp = p
                    except ValueError:
                        dp = p
                    self.bl_list.insert("end", "● ", "dot"); self.bl_list.insert("end", f"{n}  ", "name"); self.bl_list.insert("end", dp, "path")
                if len(bl) > 3: self.bl_scroll.pack(side="right", fill="y")
                else: self.bl_scroll.pack_forget()
            self.bl_list.config(state="disabled")
            if refit: self._fit_window()

        def _toggle_plugins(self):
            self.plugins_expanded = not self.plugins_expanded
            if self.plugins_expanded:
                self.lbl_achev.config(text="▾"); self.abody.pack(fill="x", pady=(6, 0))
            else:
                self.lbl_achev.config(text="▸"); self.abody.pack_forget()
            self._fit_window()

        def _update_plugins_summary(self):
            tot = len(self.plugin_vars)
            act = sum(1 for v in self.plugin_vars.values() if v["enabled"].get())
            names = ", ".join(self.plugin_vars.keys()) if tot else "none"
            self.lbl_asum.config(text=f"{act}/{tot} active  •  {names}")

        def _render_plugin_params(self):
            for ch in self.apbox.winfo_children(): ch.destroy()
            name = self.var_selected_plugin.get()
            if name not in loaded_plugins or name not in self.plugin_vars:
                tk.Label(self.apbox, text="Drop .py plugins into ./plugins/ and click Reload.", font=(self.mono_font, 8), fg=TEXT_DIM, bg=BG_INPUT).pack(anchor="w")
                return
            info, av = loaded_plugins[name]["info"], self.plugin_vars[name]
            self.chk_aen.config(variable=av["enabled"])
            tk.Label(self.apbox, text=f"Hook: {info.get('hook', 'on_render_done')}  •  {info.get('description', '')}", font=(self.mono_font, 7), fg=TEXT_DIM, bg=BG_INPUT).pack(anchor="w", pady=(0, 6))
            for p in info.get("params", []):
                pk = p.get("key")
                if not pk or pk not in av["params"]: continue
                if p.get("type") == "bool":
                    tk.Checkbutton(self.apbox, text=p.get("label", pk), variable=av["params"][pk], bg=BG_INPUT, fg=TEXT_BODY, activebackground=BG_INPUT, selectcolor=BG_CARD, font=(self.ui_font, 8), highlightthickness=0, bd=0).pack(anchor="w", pady=(2, 0))
                else:
                    tk.Label(self.apbox, text=p.get("label", pk), font=(self.ui_font, 7, "bold"), fg=TEXT_MUTED, bg=BG_INPUT).pack(anchor="w")
                    self._entry(self.apbox, av["params"][pk], 32)[0].pack(fill="x", pady=(1, 4))

        def _reload_plugins(self):
            load_plugins_from_dir()
            self._sync_plugin_vars()
            keys = list(loaded_plugins.keys()) or ["None"]
            self.plugin_dd._set_opts(keys)
            if self.var_selected_plugin.get() not in keys:
                self.var_selected_plugin.set(keys[0])
            self._update_plugins_summary()
            self._render_plugin_params()
            self._fit_window()

        def _open_plugins_dir(self):
            os.makedirs(PLUGINS_DIR, exist_ok=True)
            if platform.system() == "Windows":
                os.startfile(PLUGINS_DIR)
            else:
                subprocess.Popen(["xdg-open", PLUGINS_DIR])

        def _apply_accent_theme(self, key):
            if key not in ACCENT_THEMES: return
            self.var_accent.set(key); t = ACCENT_THEMES[key]
            self._logo_img = self._render_logo(42, t["grad_a"], t["grad_b"])
            self._logo_lbl.config(image=self._logo_img)
            self._icon_64 = self._render_logo(64, t["grad_a"], t["grad_b"], True)
            self._icon_32 = self._render_logo(32, t["grad_a"], t["grad_b"], True)
            self.iconphoto(True, self._icon_64, self._icon_32)
            self.lbl_accent.config(text=f"Accent Color: {t['label']}")
            for sk, f in self._swatch_frames.items():
                f.config(highlightbackground=TEXT_PRIMARY if sk == key else BORDER_SUBTLE, highlightthickness=2 if sk == key else 1, bg="#27272a" if sk == key else BG_CARD)
            alive_menus = []
            for m in self._dropdown_menus:
                try:
                    if m.winfo_exists():
                        m.config(activebackground=t["hover"])
                        alive_menus.append(m)
                except tk.TclError:
                    pass
            self._dropdown_menus = alive_menus
            alive_wraps = []
            for wrap, ent in self._entry_wraps:
                try:
                    if ent.winfo_exists():
                        ent.config(insertbackground=t["light"])
                        alive_wraps.append((wrap, ent))
                except tk.TclError:
                    pass
            self._entry_wraps = alive_wraps
            self.btn_open._base_bg, self.btn_open._hover_bg = t["hover"], t["base"]
            self.btn_open.config(bg=t["hover"], activebackground=t["base"])
            if not self.server_running:
                self.btn_start.config(bg=t["hover"], activebackground=t["base"])
            else:
                self._on_launcher_setting_changed(immediate=True)

        def _on_plugin_changed(self, immediate=False):
            if self._plugin_save_after_id is not None:
                try:
                    self.after_cancel(self._plugin_save_after_id)
                except Exception:
                    pass
                self._plugin_save_after_id = None
            if immediate:
                self._push_plugin_vars_to_backend()
                save_plugins_config()
            else:
                self._plugin_save_after_id = self.after(450, self._commit_plugin_save)

        def _commit_plugin_save(self):
            self._plugin_save_after_id = None
            self._push_plugin_vars_to_backend()
            save_plugins_config()

        def _on_launcher_setting_changed(self, immediate=False):
            if not self.server_running:
                return
            if self._live_apply_after_id is not None:
                try:
                    self.after_cancel(self._live_apply_after_id)
                except Exception:
                    pass
                self._live_apply_after_id = None
            if immediate:
                self._commit_live_launcher_settings()
            else:
                self._live_apply_after_id = self.after(500, self._commit_live_launcher_settings)

        def _commit_live_launcher_settings(self):
            self._live_apply_after_id = None
            if not self.server_running:
                return
            bip = BIND_MODES.get(self.var_bind_label.get(), "0.0.0.0")
            port_str = self.var_port.get().strip()
            hp_str = self.var_helper_port.get().strip()
            apply_launcher_live_settings(
                bip,
                port_str or str(PORT),
                self.var_pin.get(),
                self.var_workdir.get().strip() or WORK_DIR,
                self.var_blender_dir.get().strip(),
                hp_str or str(DEFAULT_HELPER_PORT),
                self.var_self_node.get(),
                self.var_server_explorer.get(),
                self.var_site_name.get().strip() or "WDSRender",
                self.var_host_label.get().strip() or "Self / DAEPC-2",
                self.var_accent.get(),
            )
            self._save_launcher_cfg()
            self.lbl_hint.config(text=f"Running on {HOST_BIND}:{PORT}", fg=TEXT_BODY)

        def _toggle_pin(self):
            self.show_pin = not self.show_pin
            self.pin_ent.config(show="" if self.show_pin else "•")
            self.btn_pin.config(text="Hide" if self.show_pin else "Show")

        def _browse(self, var):
            d = filedialog.askdirectory(initialdir=var.get() or ".")
            if d: var.set(d)

        def _update_url(self):
            bip = BIND_MODES.get(self.var_bind_label.get(), "0.0.0.0")
            p = self.var_port.get().strip() or "9000"
            self.lbl_url.config(text=f"http://{self.lan_ip if bip == '0.0.0.0' else bip}:{p}")

        def _copy_url(self):
            self.clipboard_clear(); self.clipboard_append(self.lbl_url.cget("text"))
            self._log_q.put(f"[UI] Copied URL: {self.lbl_url.cget('text')}\n")

        def _open_dash(self):
            webbrowser.open(self.lbl_url.cget("text"))

        def _drain_logs(self):
            lines = []
            while not self._log_q.empty():
                try: lines.append(self._log_q.get_nowait())
                except queue.Empty: break
            if lines:
                self.console.config(state="normal")
                self.console.insert("end", "".join(lines))
                if int(self.console.index("end-1c").split(".")[0]) > 400:
                    self.console.delete("1.0", "100.0")
                self.console.see("end")
                self.console.config(state="disabled")
            self.after(100, self._drain_logs)

        def _toggle_server(self):
            t = ACCENT_THEMES[self.var_accent.get()]
            if not self.server_running:
                self._save_launcher_cfg()
                bip = BIND_MODES.get(self.var_bind_label.get(), "0.0.0.0")
                port = int(self.var_port.get().strip() or "9000")
                hp = int(self.var_helper_port.get().strip() or "9001")
                start_wds_server(
                    bip, port, self.var_pin.get(), self.var_workdir.get().strip() or "./workfiles",
                    self.var_blender_dir.get().strip(), hp, self.var_self_node.get(), self.var_server_explorer.get(),
                    self.var_site_name.get().strip() or "WDSRender", self.var_host_label.get().strip() or "Self / DAEPC-2", self.var_accent.get(),
                )
                self.server_running = True
                self.btn_start.config(text="■  STOP SERVER", bg=ROSE_HOVER, activebackground=ROSE)
                self.lbl_hint.config(text=f"Running on {bip}:{port}", fg=TEXT_BODY)
            else:
                if self._live_apply_after_id is not None:
                    try:
                        self.after_cancel(self._live_apply_after_id)
                    except Exception:
                        pass
                    self._live_apply_after_id = None
                stop_wds_server()
                self.server_running = False
                self.btn_start.config(text="▶  START SERVER", bg=t["hover"], activebackground=t["base"])
                self.lbl_hint.config(text="Stopped — Ready to launch", fg=TEXT_DIM)

        def _on_close(self):
            self._save_launcher_cfg()
            stop_wds_server()
            self.destroy()

    WDSServerGUI().mainloop()


if __name__ == '__main__':
    if "--nogui" in sys.argv:
        start_wds_server(HOST_BIND, PORT, PIN_CODE, WORK_DIR, BLENDER_SEARCH_DIR, DEFAULT_HELPER_PORT, ENABLE_SELF_NODE, ALLOW_SERVER_EXPLORER, "WDSRender", "Self / DAEPC-2", "blue")
        try:
            while True:
                time.sleep(1)
        except KeyboardInterrupt:
            stop_wds_server()
    else:
        run_launcher_gui()
