# WDSRender

A lightweight distributed Blender render farm , complete with server launcher, worker node launcher, web dashboard, and Blender add-on.

<p align="center"><a href="https://github.com/SiemenLens/WDSRender/releases"><img src="https://img.shields.io/badge/Download_from_releases_here-2563eb?style=flat&logo=github" height="32" alt="Download from releases here"></a></p>
<p align="center">
  <img src="assets/dashboard2.png" width="850" alt="WDSRender Web Dashboard">
</p>

## Features

- **Distributed Frame Rendering:** Splits animations across the host PC (`Self`) and any number of remote `WDSHelper` worker nodes on your LAN.
- **Persistent Blender Sessions:** Keeps the `.blend` file loaded in memory between frames via IPC for fast frame-to-frame rendering (with an optional *Restart Blender Per Frame* toggle to clear VRAM).
- **Web Dashboard:**
  - Live per-node hardware telemetry (CPU, GPU, temperature, RAM, disk) and live render stats (frame, tiles, samples, memory, time, ETA).
  - Interactive **Frame Matrix** with hover previews, **Frame Gallery / Lightbox**, and right-click options to download individual PNG/FON files or delete & re-render frames.
  - Per-node collapsible previews, render-time graphs, and live console logs.
  - Project overrides (Engine, Scene, Camera, Resolution, GPU `OptiX`/`CUDA` or CPU, Samples, Frame Range, Timeout, Assigned PCs).
  - Drag-and-drop queue reordering, search/sort/active filters, project **Folders**, and a **Deleted Renders** trash bin with restore/purge.
  - One-click **ZIP** frame sequence export, **FON** (Compositor File Output Node) collection & download, and **MP4** preview/export (via FFmpeg).
  - General Server Settings (global Blender version matching, UI element visibility toggles, dark/light mode).
- **Crash & Timeout Recovery:** Automatically returns timed-out or crashed frames to the queue and excludes unstable nodes after repeated failures.
- **Plugin Support:** Drop Python scripts into the `plugins/` folder for `on_render_done` hooks (configurable directly in `WDSServer`).
- **Blender Add-on (`WDSRender`):** Package, collect/repath external assets automatically, and submit directly from Blender.

---

## Components

| Component | File / Executable | Role |
| :--- | :--- | :--- |
| **WDSServer** | `WDSServer-*.exe` / `app.py` | Master coordinator, web dashboard (default port `9000`), and optional local render node. |
| **WDSHelper** | `WDSHelper-*.exe` / `helpernode.py` | Remote worker node that receives frames and sends rendered PNG/FON outputs back (default port `9001`). |
| **Blender Add-on** | `WDSRender-Add-On-*.zip` / `__init__.py` | Blender 4.0+ add-on for packaging and sending open projects straight to `WDSServer`. |

<p align="center">
  <img src="assets/wdsserver.png" width="48%" alt="WDSServer Launcher">
  <img src="assets/wdshelper.png" width="48%" alt="WDSHelper Launcher">
</p>

---

## Setup & Installation

### 1. Run the Master Server (`WDSServer`)
**Using the executable:**
1. Run `WDSServer` anywhere—no files are created next to the `.exe`. All server data (`workfiles/`, `plugins/`, and `wdsserver_config.json`) is stored in **`%APPDATA%\WDSRender`** on Windows. If you don't want WDSRender to use your `C:` drive for render files, change the **Workfiles Directory** in `WDSServer` (`wdsserver_config.json` and `plugins/` remain in `%APPDATA%\WDSRender`).
2. Configure **Network Access** (`LAN + Local` for multi-PC rendering), **Port** (default `9000`), **Access PIN** (default `1234`), and **Blender Directory** if Blender isn't in the default path.
3. Click **Start Server**, then click **Open ↗** (or visit `http://<server-ip>:9000`) and unlock with your PIN.

**Running from Python instead of `.exe`:**
```bash
pip install flask psutil imageio-ffmpeg
python app.py
```
*(Creates `workfiles/`, `plugins/`, and `wdsserver_config.json` next to `app.py` by default. Use `python app.py --nogui` for headless mode; `imageio-ffmpeg` is optional and only needed for MP4 generation.)*

**Loading Plugins (Optional):**
1. Download the `.py` plugin(s) you want from the `plugins/` folder in this GitHub repository.
2. Copy them into:
   - **`%APPDATA%\WDSRender\plugins`** when running from the `.exe`
   - The **`plugins/`** folder next to `app.py` when running from Python
   *(You can also expand **Loaded Plugins** in `WDSServer` and click **Open Folder** to open the right directory automatically.)*
3. Click **↻ Reload**, pick the plugin from the dropdown, check **Enabled**, and configure its parameters.

---

### 2. Add Remote Worker Nodes (`WDSHelper`) — *Optional*
**Using the executable:**
1. Copy `WDSHelper` onto each worker PC and launch it. Like the server `.exe`, it keeps the `.exe` folder clean and stores `helper_workfiles/` and `wdshelper_config.json` in **`%APPDATA%\WDSRender`**. As with `WDSServer`, if you don't want the `C:` drive to be used for render files, change the **Workfolder** path in `WDSHelper`.
2. Set a **Node Name**, **Port** (default `9001`), and **Helper Password** (default `1234`).
3. Click **Start Helper** and copy the **Connect Address** shown at the bottom (e.g. `192.168.1.50:9001`).
4. In the **WDSRender Web Dashboard**, open **Nodes** → enter the helper's `IP:Port` and password → click **Add**.

**Running from Python instead of `.exe`:**
```bash
pip install flask psutil
python helpernode.py
```
*(Headless mode: `python helpernode.py --nogui --port 9001 --password 1234`.)*

> **Firewall note:** Allow TCP ports `9000` (on the server) and `9001` (on helpers) through your local firewall for LAN rendering.

---

### 3. Install & Use the Blender Add-on
<p align="center">
  <img src="assets/Blender-Addon.png" width="360" alt="WDSRender Blender Add-on">
</p>

1. In Blender (`4.0+`), go to **Edit → Preferences → Add-ons → Install...**, select `WDSRender-Add-On-*.zip` (or zip `__init__.py`), and enable **Render: WDSRender**.
2. Open the add-on panel in **3D Viewport → Sidebar (`N`) → WDSRender** (or **Properties → Render → WDSRender**).
3. Enter your **Server IP** (e.g. `192.168.1.10:9000`) and **Password** (your server PIN).
4. Adjust your options:
   - **Project Settings:** Render Animation or Single Frame (`Current` / `Custom`), Timeout, Restart Blender Per Frame, and Redirect FONs.
   - **Queue Options:** Analyze Project on upload, Start Rendering Automatically, Render as Priority (places it right above the active render), and Folder assignment (click **Sync Folders** to fetch folders from the server).
5. Click **Send to WDSRender** (or use **File → Send to WDSRender...** / **Render → Send to WDSRender...** for a quick popup).
   - The add-on autosaves your file, copies external textures/caches/fonts/libraries into an isolated temp package with relative paths (without altering your open project), zips it, and uploads it straight to the queue.
