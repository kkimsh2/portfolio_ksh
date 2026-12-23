"""영상 · 콘티 동기화 포트폴리오 (Streamlit 단일 파일 앱)

실행:   pip install "streamlit>=1.69" pillow requests
        streamlit run app.py

관리자 비밀번호 (위에서부터 먼저 찾은 값을 사용):
  1) .streamlit/secrets.toml 의  admin_password = "..."
  2) 환경변수 ADMIN_PASSWORD
  3) 아래 '1. 설정'의 DEFAULT_ADMIN_PASSWORD

데이터는 모두 data/ 폴더에 저장됩니다. (환경변수 PORTFOLIO_DATA_DIR 로 위치 변경 가능)
"""

from __future__ import annotations

import hashlib
import hmac
import html
import io
import json
import os
import re
import secrets
import shutil
import threading
import time
import uuid
from contextlib import asynccontextmanager, contextmanager
from pathlib import Path
from urllib.parse import parse_qs, unquote, urljoin, urlparse

import pandas as pd
import requests
import streamlit as st
from PIL import Image, ImageOps
from starlette.concurrency import run_in_threadpool
from starlette.requests import ClientDisconnect
from starlette.responses import FileResponse, JSONResponse, Response
from starlette.routing import Route
from streamlit import config as st_config

# ─────────────────────────────────────────────────────────────────────────────
# 1. 설정
# ─────────────────────────────────────────────────────────────────────────────

DEFAULT_ADMIN_PASSWORD = "admin1212"  # 이 파일을 공개 저장소에 올릴 때는 secrets.toml 로 옮기세요

MAX_VIDEO_BYTES = 5 * 1024**3  # 5GB
CHUNK_BYTES = 8 * 1024**2  # 브라우저가 한 번에 보내는 조각 크기
VIDEO_TYPES = {
    "mp4": "video/mp4",
    "m4v": "video/mp4",
    "mov": "video/mp4",  # H.264 MOV 는 mp4 로 알려야 브라우저가 재생한다
    "webm": "video/webm",
}
IMAGE_TYPES = ["png", "jpg", "jpeg", "webp", "bmp"]
PROJECT_KINDS = ["3D", "2D", "디자인"]
CUT_GROUPS = ["메인 시퀀스", "액션 보드", "오프닝", "엔딩"]
OBJECT_KINDS = ["캐릭터", "소품", "메카닉", "탈것"]
ENV_KINDS = ["사이버펑크", "도시 야경", "자연 / 야외", "실내"]

DATA_DIR = Path(os.environ.get("PORTFOLIO_DATA_DIR", Path(__file__).parent / "data"))
FILES_DIR = DATA_DIR / "files"
TEMP_DIR = DATA_DIR / "uploading"
DB_PATH = DATA_DIR / "library.json"
for _dir in (FILES_DIR, TEMP_DIR):
    _dir.mkdir(parents=True, exist_ok=True)
for _part in TEMP_DIR.glob("*.part"):  # 일주일 넘게 이어 올리지 않은 임시 파일 정리
    if time.time() - _part.stat().st_mtime > 7 * 86400:
        _part.unlink(missing_ok=True)

DARK_THEME = {
    "theme.base": "dark",
    "theme.primaryColor": "#FF4B4B",
    "theme.backgroundColor": "#0E1117",
    "theme.secondaryBackgroundColor": "#1C1F28",
}


# ─────────────────────────────────────────────────────────────────────────────
# 2. 저장소 (JSON + 파일)
# ─────────────────────────────────────────────────────────────────────────────

_db_lock = threading.RLock()


def new_id() -> str:
    return uuid.uuid4().hex


def new_project(title: str, category: str = "2D") -> dict:
    return {
        "id": new_id(),
        "title": title,
        "category": category,
        "hidden": False,
        "cover": "",
        "subtitle": "",
        "tags": [],
        "fit": "contain",
        "info_rows": [],
        "info_md": "",
        "videos": [],
        "objects": [],
    }


def default_db() -> dict:
    project = new_project("'도시의 여정' (City Journey)")
    project["subtitle"] = "감독 & 원화: 김민우 | 16:9 4K 애니메이션 & 스토리보드 아카이브"
    project["tags"] = ["2D/3D 애니메이션", "스토리보드", "배경 원화"]
    return {
        "site": {
            "title": "김민우 • 영상 & 일러스트 포트폴리오",
            "name": "김민우 (Min-woo Kim)",
            "role": "비디오 & 일러스트레이터",
            "bio": "시네마틱 영상 연출, 스토리보드 & 배경 원화",
            "avatar": "",
        },
        "projects": [project],
    }


def load_db() -> dict:
    with _db_lock:
        if not DB_PATH.exists():
            save_db(default_db())
        db = json.loads(DB_PATH.read_text(encoding="utf-8"))
    for project in db["projects"]:  # 이전 버전에서 저장한 데이터에 새 항목 채우기
        project.setdefault("category", "2D")
        project.setdefault("cover", "")
        for item in (project, *project["videos"], *project["objects"]):
            item.setdefault("hidden", False)
    return db


def save_db(db: dict) -> None:
    with _db_lock:
        tmp = DB_PATH.with_suffix(".tmp")
        tmp.write_text(json.dumps(db, ensure_ascii=False, indent=2), encoding="utf-8")
        os.replace(tmp, DB_PATH)  # 저장 중 꺼져도 기존 파일이 깨지지 않는다


@contextmanager
def edit_db():
    """with edit_db() as db: 안에서 수정하면 블록이 끝날 때 저장된다."""
    with _db_lock:
        db = load_db()
        yield db
        save_db(db)


def by_id(items: list[dict], item_id: str | None) -> dict | None:
    return next((item for item in items if item["id"] == item_id), None)


def visible(items: list[dict]) -> list[dict]:
    return [item for item in items if not item["hidden"]]


def find_video(db: dict, video_id: str) -> dict | None:
    return next((v for p in db["projects"] for v in p["videos"] if v["id"] == video_id), None)


def delete_files(*names: str) -> None:
    for name in names:
        if name and FILE_NAME.fullmatch(name):
            (FILES_DIR / name).unlink(missing_ok=True)


def delete_video_files(video: dict) -> None:
    delete_files(video["source"].get("file", ""))
    for cut in video["cuts"]:
        delete_files(cut["image"], cut["thumb"])


def save_image(raw: bytes) -> tuple[str, str]:
    """원본 비율을 지켜 큰 이미지와 썸네일을 저장한다. (표시 크기는 화면에서 통일)"""
    image = ImageOps.exif_transpose(Image.open(io.BytesIO(raw)))
    if image.mode in ("RGBA", "LA", "P"):
        rgba = image.convert("RGBA")
        image = Image.new("RGB", rgba.size, "white")
        image.paste(rgba, mask=rgba.getchannel("A"))
    image = image.convert("RGB")
    names = []
    for width in (1920, 640):
        copy = image.copy()
        copy.thumbnail((width, width), Image.Resampling.LANCZOS)
        name = f"{new_id()}.jpg"
        copy.save(FILES_DIR / name, "JPEG", quality=88)
        names.append(name)
    return names[0], names[1]


def store_images(uploads) -> tuple[list[dict], list[str]]:
    """업로드된 이미지들을 파일명 순서로 저장. (성공 목록, 실패한 파일명) 반환."""

    def natural(upload):
        return [int(s) if s.isdigit() else s.lower() for s in re.split(r"(\d+)", upload.name)]

    saved, failed = [], []
    for upload in sorted(uploads, key=natural):
        try:
            image, thumb = save_image(upload.getvalue())
        except Exception:  # 손상되었거나 이미지가 아닌 파일
            failed.append(upload.name)
            continue
        saved.append(
            {"id": new_id(), "image": image, "thumb": thumb, "title": Path(upload.name).stem}
        )
    return saved, failed


def file_url(name: str) -> str:
    return f"app/static/library/{name}" if name else ""


# ─────────────────────────────────────────────────────────────────────────────
# 3. 파일 서버 라우트: 5GB 영상을 메모리에 올리지 않고 업로드/재생
#    (st.file_uploader 와 st.video(경로)는 파일 전체를 RAM 에 올리기 때문에 별도 처리)
# ─────────────────────────────────────────────────────────────────────────────

FILE_NAME = re.compile(r"[0-9a-f]{32}\.(mp4|m4v|mov|webm|jpg)")
TOKEN_SECRET = secrets.token_bytes(32)
_busy_uploads: set[str] = set()


def make_upload_token(hours: int = 12) -> tuple[str, int]:
    expires = int(time.time()) + hours * 3600
    signature = hmac.new(TOKEN_SECRET, str(expires).encode(), hashlib.sha256).hexdigest()
    return f"{expires}.{signature}", expires


def token_ok(token: str) -> bool:
    expires, _, signature = token.partition(".")
    if not expires.isdigit() or int(expires) < time.time():
        return False
    expected = hmac.new(TOKEN_SECRET, expires.encode(), hashlib.sha256).hexdigest()
    return hmac.compare_digest(expected, signature)


def upload_temp_path(name: str, size: int, modified: str) -> Path:
    """같은 파일이면 항상 같은 임시 파일 → 끊긴 지점부터 이어 올릴 수 있다."""
    digest = hashlib.sha256(f"{name}|{size}|{modified}".encode()).hexdigest()[:32]
    return TEMP_DIR / f"{digest}.part"


def extension_of(name: str) -> str:
    return Path(name).suffix.lower().lstrip(".")


async def serve_library_file(request):
    name = request.path_params["name"]
    path = FILES_DIR / name
    if not FILE_NAME.fullmatch(name) or not path.is_file():
        return Response("Not found", status_code=404)
    mime = "image/jpeg" if name.endswith(".jpg") else VIDEO_TYPES[extension_of(name)]
    # FileResponse 가 Range 요청을 처리하므로 5GB 영상도 원하는 위치로 바로 이동된다
    return FileResponse(
        path, media_type=mime, headers={"Cache-Control": "public, max-age=31536000, immutable"}
    )


async def receive_chunk(request):
    """GET: 지금까지 받은 크기 / POST: offset 위치에 조각 이어쓰기"""
    if not token_ok(request.headers.get("x-upload-token", "")):
        return JSONResponse({"error": "로그인이 만료되었습니다. 새로고침 후 다시 로그인하세요."}, 403)
    query = request.query_params
    name = query.get("name", "")
    try:
        size, offset = int(query["size"]), int(query.get("offset", 0))
    except (KeyError, ValueError):
        return JSONResponse({"error": "잘못된 요청입니다."}, 400)
    if extension_of(name) not in VIDEO_TYPES:
        return JSONResponse({"error": "mp4, m4v, mov, webm 파일만 올릴 수 있습니다."}, 415)
    if not 0 < size <= MAX_VIDEO_BYTES:
        return JSONResponse({"error": "5GB 이하의 파일만 올릴 수 있습니다."}, 413)

    path = upload_temp_path(name, size, query.get("modified", ""))
    received = path.stat().st_size if path.exists() else 0
    if request.method == "GET":
        if shutil.disk_usage(DATA_DIR).free < size - received:
            return JSONResponse({"error": "서버 저장 공간이 부족합니다."}, 507)
        return JSONResponse({"received": received})
    if offset != received or path.name in _busy_uploads:
        return JSONResponse({"received": received}, 409)

    _busy_uploads.add(path.name)
    try:
        with path.open("ab") as file:
            async for block in request.stream():
                received += len(block)
                if received > size:
                    return JSONResponse({"error": "파일 크기가 맞지 않습니다."}, 400)
                await run_in_threadpool(file.write, block)
    except ClientDisconnect:  # 취소하거나 연결이 끊긴 경우: 받은 만큼 남겨 두고 나중에 이어받는다
        return Response(status_code=499)
    except OSError:
        return JSONResponse({"error": "서버에 파일을 쓰지 못했습니다. 저장 공간을 확인하세요."}, 507)
    finally:
        _busy_uploads.discard(path.name)
    return JSONResponse({"received": received})


ROUTES = [
    Route("/app/static/library/{name}", serve_library_file, methods=["GET"]),
    Route("/library-upload", receive_chunk, methods=["GET", "POST"]),
]


# ─────────────────────────────────────────────────────────────────────────────
# 4. 영상 등록 · Google Drive 가져오기
# ─────────────────────────────────────────────────────────────────────────────


def register_video(project_id: str, title: str, source: dict) -> str | None:
    video = {
        "id": new_id(),
        "title": title.strip() or "새 영상",
        "note": "",
        "hidden": False,
        "source": source,
        "markers": [],
        "cuts": [],
    }
    with edit_db() as db:
        project = by_id(db["projects"], project_id)
        if project is None:
            return None
        project["videos"].append(video)
    return video["id"]


def youtube_id(url: str) -> str | None:
    match = re.search(
        r"(?:youtu\.be/|youtube(?:-nocookie)?\.com/(?:watch\?(?:.*&)?v=|embed/|shorts/|live/|v/))"
        r"([\w-]{11})",
        url,
    )
    return match.group(1) if match else None


def drive_params(url: str) -> dict | None:
    parsed = urlparse(url.strip())
    if parsed.hostname not in ("drive.google.com", "docs.google.com", "drive.usercontent.google.com"):
        return None
    query = parse_qs(parsed.query)
    match = re.search(r"/file/(?:u/\d+/)?d/([\w-]{10,})", parsed.path)
    file_id = match.group(1) if match else query.get("id", [""])[0]
    if not re.fullmatch(r"[\w-]{10,}", file_id):
        return None
    params = {"id": file_id, "export": "download", "confirm": "t"}
    if "resourcekey" in query:
        params["resourcekey"] = query["resourcekey"][0]
    return params


DRIVE_DOWNLOAD = os.environ.get(
    "DRIVE_DOWNLOAD_URL", "https://drive.usercontent.google.com/download"
)
JOBS: dict[str, dict] = {}  # 서버 전체에서 공유하는 가져오기 작업 상태


def open_drive_file(session: requests.Session, params: dict) -> requests.Response:
    response = session.get(DRIVE_DOWNLOAD, params=params, stream=True, timeout=(15, 120))
    if "text/html" in response.headers.get("content-type", ""):
        # 큰 파일의 '바이러스 검사 불가' 확인 페이지 → 양식의 값을 그대로 다시 보낸다
        page = response.text
        form = re.search(r'<form[^>]*id="download-form"[^>]*action="([^"]+)"', page)
        fields = dict(re.findall(r'name="([^"]+)"\s+value="([^"]*)"', page))
        if not form or not fields:
            raise RuntimeError(
                "Drive 파일을 받을 수 없습니다. 공유 설정이 '링크가 있는 모든 사용자'인지 확인하세요. "
                "맞게 설정했다면 Google의 다운로드 한도를 넘은 것일 수 있습니다."
            )
        action = urljoin(response.url, html.unescape(form.group(1)))
        response = session.get(action, params=fields, stream=True, timeout=(15, 120))
        if "text/html" in response.headers.get("content-type", ""):
            raise RuntimeError("Google Drive가 다운로드를 거부했습니다. 잠시 후 다시 시도하세요.")
    if response.status_code != 200:
        raise RuntimeError(f"Google Drive 응답 오류 ({response.status_code})")
    return response


def run_drive_job(job: dict, params: dict) -> None:
    temp = TEMP_DIR / f"drive-{job['id']}.part"
    try:
        with requests.Session() as session, open_drive_file(session, params) as response:
            disposition = response.headers.get("content-disposition", "")
            match = re.search(r"filename\*=UTF-8''([^;]+)", disposition)
            if match:
                name = unquote(match.group(1))
            else:
                match = re.search(r'filename="?([^";]+)', disposition)
                # requests 는 헤더를 latin-1 로 읽으므로 한글 파일명을 복원한다
                name = match.group(1).encode("latin-1", "ignore").decode("utf-8", "ignore") if match else ""
            extension = extension_of(name)
            if extension not in VIDEO_TYPES:
                raise RuntimeError(f"지원하지 않는 형식입니다: {name or '알 수 없는 파일'}")
            job["total"] = int(response.headers.get("content-length", 0))
            if job["total"] > MAX_VIDEO_BYTES:
                raise RuntimeError("5GB를 넘는 파일입니다.")
            if shutil.disk_usage(DATA_DIR).free < job["total"]:
                raise RuntimeError("서버 저장 공간이 부족합니다.")
            with temp.open("wb") as file:
                for block in response.iter_content(1024 * 1024):
                    file.write(block)
                    job["done"] += len(block)
                    if job["done"] > MAX_VIDEO_BYTES:
                        raise RuntimeError("5GB를 넘는 파일입니다.")
            if job["total"] and job["done"] != job["total"]:
                raise RuntimeError("다운로드가 중간에 끊겼습니다. 다시 시도하세요.")
        final = f"{new_id()}.{extension}"
        os.replace(temp, FILES_DIR / final)
        title = job["title"] or Path(name).stem
        if not register_video(job["project_id"], title, {"kind": "file", "file": final, "size": job["done"]}):
            delete_files(final)
            raise RuntimeError("프로젝트가 삭제되어 영상을 등록하지 못했습니다.")
        job["state"] = "done"
    except RuntimeError as error:
        job.update(state="error", message=str(error))
    except requests.RequestException:
        job.update(state="error", message="Google Drive에 연결하지 못했습니다. 네트워크를 확인하세요.")
    except OSError:
        job.update(state="error", message="서버에 파일을 쓰지 못했습니다. 저장 공간을 확인하세요.")
    finally:
        temp.unlink(missing_ok=True)


def start_drive_job(project_id: str, title: str, params: dict) -> None:
    job = {
        "id": new_id(), "project_id": project_id, "title": title.strip(),
        "state": "running", "done": 0, "total": 0, "message": "",
    }
    JOBS[job["id"]] = job
    threading.Thread(target=run_drive_job, args=(job, params), daemon=True).start()


# ─────────────────────────────────────────────────────────────────────────────
# 5. 브라우저 컴포넌트: st.video 의 재생 위치를 읽어 콘티를 전환
# ─────────────────────────────────────────────────────────────────────────────

# 모든 컴포넌트가 공유하는 시계. st.video(<video> 또는 YouTube iframe)의 현재 시각을 읽는다.
JS_CLOCK = r"""
const clock = window.__cutClock ??= (() => {
  const c = { time: 0, duration: 0, pinned: null, subs: new Set(), el: null, running: false };
  const send = (msg) => c.el?.contentWindow?.postMessage(JSON.stringify(msg), '*');

  window.addEventListener('message', (e) => {
    if (!c.el || c.el.tagName !== 'IFRAME' || e.source !== c.el.contentWindow) return;
    let info;
    try { info = JSON.parse(e.data).info; } catch { return; }
    if (typeof info?.currentTime === 'number') c.time = info.currentTime;
    if (typeof info?.duration === 'number') c.duration = info.duration;
  });

  const attach = (el) => {
    c.el = el; c.time = 0; c.duration = 0; c.pinned = null;
    if (el?.tagName !== 'IFRAME') return;
    // YouTube 는 enablejsapi=1 이어야 재생 위치를 알려준다
    const hello = () => send({ event: 'listening', id: 1, channel: 'widget' });
    el.addEventListener('load', () => { hello(); setTimeout(hello, 800); });
    const url = new URL(el.src);
    if (url.searchParams.get('enablejsapi') !== '1') {
      url.searchParams.set('enablejsapi', '1');
      url.searchParams.set('origin', location.origin);
      el.referrerPolicy = 'strict-origin-when-cross-origin';
      el.src = url.toString();
    } else hello();
  };

  const tick = () => {
    if (!c.subs.size) { c.running = false; return; }
    const el = document.querySelector('.st-key-main_player video, .st-key-main_player iframe');
    if (el !== c.el) attach(el);
    if (el?.tagName === 'VIDEO') { c.time = el.currentTime; c.duration = el.duration || 0; }
    if (c.pinned && Math.abs(c.time - c.pinned.at) > 0.05) c.pinned = null;
    c.subs.forEach((fn) => fn());
    requestAnimationFrame(tick);
  };

  c.subscribe = (fn) => {
    c.subs.add(fn);
    if (!c.running) { c.running = true; requestAnimationFrame(tick); }
    return () => c.subs.delete(fn);
  };
  c.seek = (t) => {
    c.pinned = null;
    if (c.el?.tagName === 'VIDEO') c.el.currentTime = t;
    else if (c.el) { c.time = t; send({ event: 'command', func: 'seekTo', args: [t, true] }); }
  };
  c.pin = (index) => { c.pinned = { index, at: c.time }; };
  // n번째 마킹 ~ 다음 마킹 직전 = n번째 콘티. 첫 마킹 전이면 -1
  c.indexAt = (d) => {
    const n = Math.min(d.markers.length, d.cuts.length);
    let i = -1;
    while (i + 1 < n && d.markers[i + 1] <= c.time + 0.02) i++;
    return i;
  };
  return c;
})();

const fmt = (t, frac = 0) => {
  const scale = 10 ** frac;
  t = Math.floor(Math.max(0, t || 0) * scale + 1e-6) / scale;
  const h = Math.floor(t / 3600), m = Math.floor(t / 60) % 60, s = t % 60;
  const ss = s.toFixed(frac).padStart(frac ? 3 + frac : 2, '0');
  return (h ? h + ':' : '') + String(m).padStart(2, '0') + ':' + ss;
};
const make = (tag, cls, text) => {
  const el = document.createElement(tag);
  if (cls) el.className = cls;
  if (text != null) el.textContent = text;
  return el;
};
const pad2 = (n) => String(n).padStart(2, '0');
"""

PANEL_HTML = """
<div class="panel" aria-live="off">
  <div class="frame"><img alt=""><div class="empty"></div><span class="badge"></span></div>
  <div class="head"><strong class="title"></strong><span class="group"></span></div>
  <p class="note"></p>
  <p class="next"></p>
</div>
"""
PANEL_CSS = """
.panel { font-family: var(--st-font); color: var(--st-text-color); }
.frame { position: relative; aspect-ratio: 16 / 9; background: #000; border-radius: .5rem; overflow: hidden;
         border: 1px solid rgba(128,136,155,.35); }
.frame img { width: 100%; height: 100%; display: block; }
.empty { position: absolute; inset: 0; display: grid; place-items: center; text-align: center; padding: 1rem;
         color: #a3a8b8; font-size: .9rem; }
.empty:empty { display: none; }
.badge { position: absolute; left: .6rem; bottom: .6rem; padding: .2rem .55rem; border-radius: .3rem;
         background: #c62f35; color: #fff; font-size: .78rem; font-weight: 600; font-variant-numeric: tabular-nums; }
.badge.idle { background: #3a3f4d; }
.badge:empty { display: none; }
.head { display: flex; flex-wrap: wrap; align-items: center; gap: .5rem; margin-top: .75rem; }
.title { font-size: 1.05rem; overflow-wrap: anywhere; }
.group { font-size: .75rem; padding: .1rem .5rem; border-radius: .3rem; background: rgba(128,136,155,.18); color: color-mix(in srgb, currentColor 72%, transparent); }
.group:empty { display: none; }
p { margin: .4rem 0 0; font-size: .9rem; line-height: 1.55; overflow-wrap: anywhere; white-space: pre-line; }
.next { color: color-mix(in srgb, currentColor 72%, transparent); font-size: .8rem; font-variant-numeric: tabular-nums; }
"""
PANEL_JS = (
    JS_CLOCK
    + r"""
export default function ({ data, parentElement }) {
  const $ = (s) => parentElement.querySelector(s);
  const img = $('.frame img'), badge = $('.badge');
  img.style.objectFit = data.fit;
  data.cuts.forEach((c) => { new Image().src = c.src; });

  // '비디오' 탭에서 다른 영상을 고르면 플레이어 위치로 올라간다
  if (clock.projectId === data.project_id && clock.videoId !== data.video_id)
    document.querySelector('.st-key-main_player')?.scrollIntoView({ behavior: 'smooth', block: 'center' });
  clock.projectId = data.project_id;
  clock.videoId = data.video_id;

  let last = null;
  const draw = () => {
    const live = clock.indexAt(data);
    const index = clock.pinned ? clock.pinned.index : live;
    const key = index + '|' + live + '|' + !!clock.pinned;
    if (key === last) return;
    last = key;
    const cut = data.cuts[Math.max(index, 0)];
    img.style.display = cut ? '' : 'none';
    $('.empty').textContent = cut ? '' : '등록된 콘티가 없습니다';
    if (!cut) { badge.textContent = ''; $('.title').textContent = $('.group').textContent = ''; return; }
    const n = Math.max(index, 0);
    const marked = n < data.markers.length;
    if (img.getAttribute('src') !== cut.src) img.src = cut.src;
    img.alt = '콘티 ' + (n + 1) + ' ' + cut.title;
    badge.className = 'badge' + (index === live && live >= 0 ? '' : ' idle');
    badge.textContent = '콘티 ' + pad2(n + 1) + (marked ? ' · ' + fmt(data.markers[n]) : '')
      + (index < 0 ? ' · 시작 전' : '');
    $('.title').textContent = cut.title;
    $('.group').textContent = cut.group;
    $('.note').textContent = cut.note;
    const next = live + 1;
    $('.next').textContent = live >= 0 && next < Math.min(data.markers.length, data.cuts.length)
      ? '다음 콘티 ' + pad2(next + 1) + ' · ' + fmt(data.markers[next]) : '';
  };
  return clock.subscribe(draw);
}
"""
)

STRIP_HTML = """
<div class="strip">
  <div class="rail" title="클릭하면 해당 위치로 이동합니다"><div class="line"><div class="fill"></div></div><div class="ticks"></div></div>
  <div class="slider">
    <button class="nav prev" type="button" aria-label="이전 콘티 보기">‹</button>
    <div class="track" tabindex="0" aria-label="콘티 목록"></div>
    <button class="nav next" type="button" aria-label="다음 콘티 보기">›</button>
  </div>
</div>
"""
STRIP_CSS = """
.strip { font-family: var(--st-font); color: var(--st-text-color); }
.rail { position: relative; height: 2rem; margin: 0 .6rem .5rem; cursor: pointer; }
.line { position: absolute; left: 0; right: 0; bottom: .2rem; height: 4px; border-radius: 2px; background: #3a3f4d; }
.fill { height: 100%; width: 0; border-radius: 2px; background: var(--st-primary-color); }
.tick { position: absolute; bottom: 0; transform: translateX(-50%); border: 0; padding: 0; background: none;
        cursor: pointer; display: flex; flex-direction: column; align-items: center; gap: 2px; font-family: inherit; }
.tick b { min-width: 1.15rem; padding: 0 .2rem; line-height: 1.15rem; border-radius: .25rem; font-size: .7rem;
          background: #3a3f4d; color: #fff; box-sizing: border-box; text-align: center; }
.tick i { width: 2px; height: .65rem; background: #8b91a3; }
.tick.on b { background: #c62f35; } .tick.on i { background: var(--st-primary-color); }
.tick.extra { opacity: .45; }
.slider { position: relative; }
.track { display: flex; gap: .75rem; overflow-x: auto; padding: 4px 4px .6rem; scrollbar-width: thin;
         scrollbar-color: #4a5060 transparent; overscroll-behavior-x: contain; }
.card { flex: 0 0 196px; width: 196px; padding: 0; border: 0; background: none; color: inherit; font-family: inherit;
        text-align: left; cursor: pointer; }
.thumb { position: relative; width: 196px; height: 110px; border-radius: .45rem; overflow: hidden; background: #000;
         box-shadow: 0 0 0 1px rgba(128,136,155,.35); }
.thumb img { width: 100%; height: 100%; display: block; }
.card.on .thumb { box-shadow: 0 0 0 3px var(--st-primary-color); }
.flag { display: none; position: absolute; left: 50%; bottom: .35rem; transform: translateX(-50%); white-space: nowrap;
        padding: .1rem .45rem; border-radius: .25rem; background: #c62f35; color: #fff; font-size: .68rem; font-weight: 600; }
.card.on .flag { display: block; }
.cap { margin-top: .4rem; font-size: .78rem; color: color-mix(in srgb, currentColor 72%, transparent); white-space: nowrap; overflow: hidden; text-overflow: ellipsis;
       font-variant-numeric: tabular-nums; }
.card.on .cap { color: inherit; font-weight: 600; }
.nav { position: absolute; top: 38px; z-index: 2; width: 2.1rem; height: 2.1rem; border-radius: 50%; border: 0;
       background: rgba(20,23,31,.9); color: #fff; font-size: 1.3rem; line-height: 1; cursor: pointer;
       box-shadow: 0 0 0 1px rgba(250,250,250,.25); }
.prev { left: -.35rem; } .next { right: -.35rem; }
.nav:disabled { display: none; }
.nav:hover { background: #c62f35; }
button:focus-visible, .track:focus-visible { outline: 2px solid var(--st-primary-color); outline-offset: 2px; }
.none { padding: 1.2rem; color: color-mix(in srgb, currentColor 72%, transparent); font-size: .88rem; }
"""
STRIP_JS = (
    JS_CLOCK
    + r"""
export default function ({ data, parentElement }) {
  const $ = (s) => parentElement.querySelector(s);
  const track = $('.track'), ticks = $('.ticks'), rail = $('.rail'), fill = $('.fill');
  const prev = $('.prev'), next = $('.next');
  const keepScroll = track.scrollLeft;

  const cards = data.cuts.map((cut, i) => {
    const card = make('button', 'card');
    card.type = 'button';
    const thumb = make('div', 'thumb');
    const img = make('img');
    img.src = cut.thumb; img.alt = ''; img.draggable = false; img.style.objectFit = data.fit;
    const marked = i < data.markers.length;
    const label = marked ? fmt(data.markers[i]) : (data.admin ? '마킹 없음' : '');
    thumb.append(img, make('span', 'flag', '재생 중 · ' + label));
    card.append(thumb, make('div', 'cap', [pad2(i + 1), label, cut.title].filter(Boolean).join(' · ')));
    card.title = cut.title;
    card.onclick = () => (marked && clock.el ? clock.seek(data.markers[i]) : clock.pin(i));
    return card;
  });
  track.replaceChildren(...(cards.length ? cards : [make('div', 'none', '등록된 콘티가 없습니다.')]));
  track.scrollLeft = keepScroll;

  const marks = data.markers.map((t, i) => {
    const tick = make('button', 'tick' + (i < data.cuts.length ? '' : ' extra'));
    tick.type = 'button';
    tick.title = '마킹 ' + (i + 1) + ' · ' + fmt(t);
    tick.setAttribute('aria-label', tick.title);
    tick.append(make('b', '', i + 1), make('i'));
    tick.onclick = (e) => { e.stopPropagation(); clock.seek(t); };
    return tick;
  });
  ticks.replaceChildren(...marks);
  rail.onclick = (e) => {
    const r = rail.getBoundingClientRect();
    if (clock.duration) clock.seek(Math.min(1, Math.max(0, (e.clientX - r.left) / r.width)) * clock.duration);
  };

  // 사용자가 직접 슬라이드하면 4초간 자동 따라가기를 멈춘다
  let touched = 0;
  const touch = () => { touched = Date.now(); };
  track.onwheel = track.onpointerdown = track.onkeydown = touch;
  const slide = (dir) => { touch(); track.scrollBy({ left: dir * track.clientWidth * 0.8, behavior: 'smooth' }); };
  prev.onclick = () => slide(-1);
  next.onclick = () => slide(1);
  const arrows = () => {
    prev.disabled = track.scrollLeft < 4;
    next.disabled = track.scrollLeft + track.clientWidth > track.scrollWidth - 4;
  };
  track.onscroll = arrows;

  let last = null, lastDuration = -1, lastWidth = 0;
  const draw = () => {
    if (track.clientWidth !== lastWidth) { lastWidth = track.clientWidth; arrows(); }
    if (clock.duration !== lastDuration) {
      lastDuration = clock.duration;
      rail.style.display = clock.duration ? '' : 'none';
      marks.forEach((m, i) => { m.style.left = Math.min(100, data.markers[i] / (clock.duration || 1) * 100) + '%'; });
    }
    if (clock.duration) fill.style.width = clock.time / clock.duration * 100 + '%';
    const index = clock.indexAt(data);
    if (index === last) return;
    last = index;
    cards.forEach((c, i) => {
      c.classList.toggle('on', i === index);
      if (i === index) c.setAttribute('aria-current', 'true'); else c.removeAttribute('aria-current');
    });
    marks.forEach((m, i) => m.classList.toggle('on', i === index));
    const card = cards[index];
    if (card && Date.now() - touched > 4000)
      track.scrollTo({ left: card.offsetLeft - (track.clientWidth - card.offsetWidth) / 2, behavior: 'smooth' });
  };
  return clock.subscribe(draw);
}
"""
)

MARK_HTML = """
<div class="bar">
  <button class="mark" type="button">현재 위치에 마킹</button>
  <output class="now">00:00.00</output>
  <span class="steps">
    <button type="button" data-step="-1">−1초</button><button type="button" data-step="-0.1">−0.1초</button>
    <button type="button" data-step="0.1">+0.1초</button><button type="button" data-step="1">+1초</button>
  </span>
  <span class="hint">단축키 M</span>
</div>
"""
MARK_CSS = """
.bar { display: flex; flex-wrap: wrap; align-items: center; gap: .6rem; font-family: var(--st-font); color: var(--st-text-color); }
button { font: inherit; font-size: .85rem; padding: .4rem .7rem; border-radius: .45rem; cursor: pointer; color: inherit;
         background: rgba(128,136,155,.18); border: 1px solid rgba(128,136,155,.35); }
button:hover { border-color: var(--st-primary-color); }
button:focus-visible { outline: 2px solid var(--st-primary-color); outline-offset: 2px; }
.mark { background: #c62f35; border-color: #c62f35; color: #fff; font-weight: 600; }
.now { font-size: 1.05rem; font-weight: 600; font-variant-numeric: tabular-nums; min-width: 5rem; }
.steps { display: inline-flex; gap: .3rem; }
.hint { color: color-mix(in srgb, currentColor 72%, transparent); font-size: .8rem; }
"""
MARK_JS = (
    JS_CLOCK
    + r"""
export default function ({ parentElement, setTriggerValue }) {
  const now = parentElement.querySelector('.now');
  const mark = () => { if (clock.el) setTriggerValue('mark', Math.round(clock.time * 100) / 100); };
  parentElement.querySelector('.mark').onclick = mark;
  parentElement.querySelectorAll('[data-step]').forEach((b) => {
    b.onclick = () => clock.seek(Math.max(0, Math.min(clock.duration || 1e9, clock.time + Number(b.dataset.step))));
  });
  const onKey = (e) => {
    const target = e.composedPath()[0];
    if (e.repeat || e.ctrlKey || e.metaKey || e.altKey || e.code !== 'KeyM') return;
    if (/^(INPUT|TEXTAREA|SELECT)$/.test(target.tagName) || target.isContentEditable) return;
    e.preventDefault(); e.stopPropagation();
    mark();
  };
  window.addEventListener('keydown', onKey, true);
  const stop = clock.subscribe(() => {
    const text = fmt(clock.time, 2);
    if (now.textContent !== text) now.textContent = text;
  });
  return () => { stop(); window.removeEventListener('keydown', onKey, true); };
}
"""
)

UPLOAD_HTML = """
<div class="box">
  <label class="drop"><input type="file" accept=".mp4,.m4v,.mov,.webm">
    <strong>영상 파일을 끌어다 놓거나 클릭해서 선택하세요</strong>
    <span>최대 5GB · MP4(H.264) 권장 · MOV, M4V, WEBM</span></label>
  <div class="progress" hidden>
    <div class="row"><span class="name"></span><button class="cancel" type="button">취소</button></div>
    <div class="line"><div class="fill"></div></div>
    <div class="stat" role="status"></div>
  </div>
  <p class="error" role="alert"></p>
</div>
"""
UPLOAD_CSS = """
.box { font-family: var(--st-font); color: var(--st-text-color); }
.drop { display: grid; gap: .35rem; place-items: center; text-align: center; padding: 2rem 1rem; border-radius: .5rem;
        cursor: pointer; background: rgba(128,136,155,.18); border: 1px dashed rgba(128,136,155,.7); }
.drop:hover, .drop.over, .drop:focus-within { border-color: var(--st-primary-color); }
.drop span { color: color-mix(in srgb, currentColor 72%, transparent); font-size: .85rem; }
.drop input { position: absolute; opacity: 0; width: 1px; height: 1px; }
.progress { padding: 1rem; border-radius: .5rem; background: rgba(128,136,155,.18); }
[hidden] { display: none; }
.row { display: flex; justify-content: space-between; align-items: center; gap: 1rem; }
.name { overflow-wrap: anywhere; font-weight: 600; font-size: .9rem; }
.line { height: 6px; margin: .7rem 0 .5rem; border-radius: 3px; background: #3a3f4d; overflow: hidden; }
.fill { height: 100%; width: 0; background: var(--st-primary-color); }
.stat { color: color-mix(in srgb, currentColor 72%, transparent); font-size: .82rem; font-variant-numeric: tabular-nums; }
.cancel { font: inherit; font-size: .82rem; padding: .25rem .7rem; border-radius: .4rem; cursor: pointer; color: inherit;
          background: none; border: 1px solid rgba(128,136,155,.35); }
.error { margin: .6rem 0 0; color: #ff8a8a; font-size: .88rem; } .error:empty { display: none; }
"""
UPLOAD_JS = r"""
const size = (n) => n >= 2 ** 30 ? (n / 2 ** 30).toFixed(2) + 'GB' : (n / 2 ** 20).toFixed(1) + 'MB';
const wait = (ms) => new Promise((r) => setTimeout(r, ms));

export default function ({ data, parentElement, setTriggerValue }) {
  const $ = (s) => parentElement.querySelector(s);
  const box = $('.box'), drop = $('.drop'), input = $('input'), panel = $('.progress');
  // 화면이 다시 그려져도 진행 중인 업로드는 유지한다
  const state = box.uploadState ??= { abort: null };
  state.token = data.token;
  state.done = (value) => setTriggerValue('uploaded', value);

  const fail = (text) => { $('.error').textContent = text; };
  const reset = () => { state.abort = null; panel.hidden = true; drop.hidden = false; input.value = ''; };

  const upload = async (file) => {
    fail('');
    if (!/\.(mp4|m4v|mov|webm)$/i.test(file.name)) return fail('mp4, m4v, mov, webm 파일만 올릴 수 있습니다.');
    if (file.size > data.max) return fail('5GB 이하의 파일만 올릴 수 있습니다. (선택한 파일: ' + size(file.size) + ')');
    if (!file.size) return fail('빈 파일입니다.');
    const abort = state.abort = new AbortController();
    drop.hidden = true; panel.hidden = false;
    $('.name').textContent = file.name;
    const base = { name: file.name, size: file.size, modified: file.lastModified };
    const call = async (method, offset, body) => {
      const res = await fetch('library-upload?' + new URLSearchParams({ ...base, offset }), {
        method, body, signal: abort.signal, headers: { 'x-upload-token': state.token },
      });
      const json = await res.json().catch(() => ({}));
      if (res.ok || res.status === 409) return json.received;
      throw Object.assign(new Error(json.error || '서버 오류 (' + res.status + ')'), { fatal: res.status < 500 || res.status === 507 });
    };
    try {
      let sent = await call('GET', 0), retry = 0;
      const start = Date.now(), from = sent;
      const show = () => {
        const speed = (sent - from) / Math.max(0.5, (Date.now() - start) / 1000);
        const left = speed ? Math.ceil((file.size - sent) / speed) : 0;
        $('.fill').style.width = sent / file.size * 100 + '%';
        $('.stat').textContent = size(sent) + ' / ' + size(file.size) + ' · ' + Math.floor(sent / file.size * 100) + '%'
          + (left ? ' · 약 ' + (left > 90 ? Math.round(left / 60) + '분' : left + '초') + ' 남음' : '')
          + (from ? ' · 이어서 올리는 중' : '');
      };
      show();
      while (sent < file.size) {
        try {
          sent = await call('POST', sent, file.slice(sent, sent + data.chunk));
          retry = 0;
          show();
        } catch (e) {
          if (e.name === 'AbortError' || e.fatal || ++retry > 8) throw e;
          $('.stat').textContent = '연결이 끊겨 다시 시도하는 중… (' + retry + '/8)';
          await wait(Math.min(15000, 1000 * 2 ** retry));
          sent = await call('GET', 0).catch(() => sent);
        }
      }
      $('.stat').textContent = '업로드 완료 · 등록하는 중…';
      state.done({ name: file.name, size: file.size, modified: String(file.lastModified) });
      setTimeout(reset, 1500);
    } catch (e) {
      reset();
      fail(e.name === 'AbortError' ? '업로드를 취소했습니다. 같은 파일을 다시 선택하면 이어서 올립니다.'
        : (e.message === 'Failed to fetch' ? '서버에 연결하지 못했습니다.' : e.message)
          + ' 같은 파일을 다시 선택하면 이어서 올립니다.');
    }
  };

  input.onchange = () => input.files[0] && upload(input.files[0]);
  $('.cancel').onclick = () => state.abort?.abort();
  drop.ondragover = (e) => { e.preventDefault(); drop.classList.add('over'); };
  drop.ondragleave = () => drop.classList.remove('over');
  drop.ondrop = (e) => {
    e.preventDefault(); drop.classList.remove('over');
    if (e.dataTransfer.files[0]) upload(e.dataTransfer.files[0]);
  };
}
"""

_component = st.components.v2.component
cut_panel = _component("cut_panel", html=PANEL_HTML, css=PANEL_CSS, js=PANEL_JS)
cut_strip = _component("cut_strip", html=STRIP_HTML, css=STRIP_CSS, js=STRIP_JS)
mark_bar = _component("mark_bar", html=MARK_HTML, css=MARK_CSS, js=MARK_JS)
video_uploader = _component("video_uploader", html=UPLOAD_HTML, css=UPLOAD_CSS, js=UPLOAD_JS)


# ─────────────────────────────────────────────────────────────────────────────
# 6. 관리자 인증
# ─────────────────────────────────────────────────────────────────────────────


def admin_password() -> str:
    try:
        if value := st.secrets.get("admin_password"):
            return str(value)
    except Exception:  # secrets.toml 이 없는 경우
        pass
    return os.environ.get("ADMIN_PASSWORD") or DEFAULT_ADMIN_PASSWORD


def is_admin() -> bool:
    return bool(st.session_state.get("is_admin"))


def upload_token() -> str:
    token, expires = st.session_state.get("upload_token", ("", 0))
    if expires - time.time() < 6 * 3600:
        token, expires = st.session_state["upload_token"] = make_upload_token()
    return token


# ─────────────────────────────────────────────────────────────────────────────
# 7. 공통 화면 요소
# ─────────────────────────────────────────────────────────────────────────────

PAGE_CSS = """
<style>
.stMainBlockContainer { max-width: 1480px; padding-top: 5rem; }
.topbar { position: fixed; top: 0; height: 3.75rem; z-index: 999991; display: flex; align-items: center; gap: .6rem;
          font-weight: 600; font-size: .95rem; pointer-events: none; max-width: 60vw; }
.topbar span:first-child { white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
@media (max-width: 900px) { .topbar { padding-left: 2.4rem; max-width: 62vw; } }
.live { font-size: .72rem; padding: .1rem .5rem; border-radius: .3rem; background: #12351f; color: #6fe39a; }
.live.admin { background: #451a1d; color: #ff9b9b; }
.tags { display: flex; flex-wrap: wrap; gap: .4rem; }
.tags span { font-size: .78rem; padding: .15rem .6rem; border-radius: .35rem; background: rgba(128,136,155,.18); color: color-mix(in srgb, currentColor 72%, transparent); }
.profile { display: flex; align-items: center; gap: .75rem; }
.profile img, .profile .initial { width: 46px; height: 46px; border-radius: 50%; object-fit: cover; flex: none; }
.profile .initial { display: grid; place-items: center; background: #3a3f4d; color: #fff; font-weight: 700; }
.profile b { display: block; font-size: .95rem; } .profile small { color: color-mix(in srgb, currentColor 72%, transparent); }
.bio { color: color-mix(in srgb, currentColor 72%, transparent); font-size: .85rem; margin-top: .8rem; }
.st-key-main_player video { aspect-ratio: 16 / 9; object-fit: contain; background: #000; }
[class*="st-key-video_card"] video { aspect-ratio: 16 / 9; object-fit: contain; background: #000; }
[class*="st-key-project_card"] { position: relative; }
[class*="st-key-project_card"]:hover { border-color: #ff4b4b; }
[class*="st-key-project_card"] .cover { margin-bottom: .7rem; }
[class*="st-key-project_card"] .cover > :first-child { width: 100%; aspect-ratio: 16 / 9; object-fit: cover; display: block;
    border-radius: .4rem; background: #000; }
[class*="st-key-project_card"] .cover .blank { background: linear-gradient(135deg, #2b3040, #14171f); }
[class*="st-key-project_card"] b { font-size: 1rem; overflow-wrap: anywhere; }
[class*="st-key-project_card"] p { margin: .3rem 0 0; font-size: .85rem; color: color-mix(in srgb, currentColor 72%, transparent); }
[class*="st-key-project_card"] small { display: block; margin-top: .4rem; color: color-mix(in srgb, currentColor 72%, transparent); }
[class*="st-key-project_card"] [data-testid="stElementContainer"] { position: static; }
[class*="st-key-project_card"] button::after { content: ""; position: absolute; inset: 0; }
.novideo { aspect-ratio: 16 / 9; display: grid; place-items: center; text-align: center; border-radius: .5rem;
           background: #000; color: #a3a8b8; border: 1px solid rgba(250,250,250,.14); }
.cards { display: grid; grid-template-columns: repeat(auto-fill, minmax(210px, 1fr)); gap: 1rem; }
.cards a { color: inherit; text-decoration: none; background: rgba(128,136,155,.18); border-radius: .5rem; overflow: hidden; }
.cards a:hover, .cards a:focus-visible { box-shadow: 0 0 0 2px #ff4b4b; }
.cards img { width: 100%; aspect-ratio: 4 / 3; object-fit: cover; display: block; background: #000; }
.cards div { padding: .75rem .85rem .9rem; }
.cards b { display: block; font-size: .92rem; overflow-wrap: anywhere; }
.cards small { display: inline-block; margin-top: .35rem; padding: .05rem .45rem; border-radius: .3rem;
               background: rgba(128,136,155,.18); color: color-mix(in srgb, currentColor 72%, transparent); }
.cards p { margin: .45rem 0 0; font-size: .82rem; color: color-mix(in srgb, currentColor 72%, transparent); white-space: pre-line; }
.info { display: grid; grid-template-columns: minmax(6rem, 11rem) 1fr; max-width: 760px; font-size: .92rem; }
.info > * { padding: .6rem 0; border-bottom: 1px solid rgba(128,136,155,.35); margin: 0; overflow-wrap: anywhere; }
.info dt { color: color-mix(in srgb, currentColor 72%, transparent); }
</style>
"""

esc = html.escape


def topbar(site: dict, admin: bool) -> None:
    label, css = ("관리자", "live admin") if admin else ("Live", "live")
    st.html(PAGE_CSS + f'<div class="topbar"><span>{esc(site["title"])}</span><span class="{css}">{label}</span></div>')


def play(source: dict) -> None:
    """모든 영상은 Streamlit 기본 플레이어(st.video)로 재생한다."""
    if source["kind"] == "file":
        st.video("/" + file_url(source["file"]), format=VIDEO_TYPES[extension_of(source["file"])])
    else:
        st.video(source["url"])


def sync_data(project: dict, video: dict, admin: bool = False) -> dict:
    return {
        "project_id": project["id"],
        "video_id": video["id"],
        "fit": project["fit"],
        "admin": admin,  # 관리 화면에서만 '마킹 없음'을 표시
        "markers": video["markers"],
        "cuts": [
            {
                "src": file_url(c["image"]), "thumb": file_url(c["thumb"]),
                "title": c["title"], "group": c["group"], "note": c["note"],
            }
            for c in video["cuts"]
        ],
    }


def player_and_cut(project: dict, video: dict, data: dict) -> None:
    left, right = st.columns([3, 2], gap="medium")
    with left, st.container(key="main_player"):
        play(video["source"])
    with right:
        cut_panel(key="cut_panel_view", data=data)


def current_video(project: dict, videos: list[dict]) -> dict | None:
    chosen = st.session_state["video_choice"].get(project["id"])
    return by_id(videos, chosen) or (videos[0] if videos else None)


def format_time(seconds: float) -> str:
    total = round(seconds * 100)
    minutes, rest = divmod(total, 6000)
    hours, minutes = divmod(minutes, 60)
    text = f"{minutes:02d}:{rest // 100:02d}.{rest % 100:02d}"
    return f"{hours}:{text}" if hours else text


def parse_time(text) -> float:
    """'83.5', '01:23.5', '1:02:03' 형식을 초로 변환. 잘못된 값이면 ValueError."""
    parts = str(text).strip().split(":")
    if not 1 <= len(parts) <= 3 or not all(re.fullmatch(r"\d+(\.\d+)?", p) for p in parts):
        raise ValueError(text)
    seconds = 0.0
    for part in parts:
        seconds = seconds * 60 + float(part)
    return round(seconds, 2)


def fingerprint(value) -> str:
    """데이터가 바뀌면 편집 표를 새로 그리기 위한 짧은 키"""
    return hashlib.md5(json.dumps(value, sort_keys=True).encode()).hexdigest()[:10]


def text(value) -> str:
    """편집 표의 빈 칸(None/NaN)을 빈 문자열로"""
    return "" if value is None or pd.isna(value) else str(value).strip()


# ─────────────────────────────────────────────────────────────────────────────
# 8. 사이드바
# ─────────────────────────────────────────────────────────────────────────────


def open_project(project_id: str | None) -> None:
    """방문자 화면 이동. 주소(?project=…)에 남겨서 새로고침과 링크 공유가 된다. None 이면 홈."""
    if project_id:
        st.query_params["project"] = project_id
    else:
        st.query_params.pop("project", None)


def in_admin_view() -> bool:
    return is_admin() and st.session_state.get("admin_view", True)


def sidebar(db: dict, admin_view: bool) -> tuple[dict | None, list[str]]:
    """(선택한 프로젝트, 오브젝트 분류 필터)를 반환. 방문자 화면에서 프로젝트가 None 이면 홈."""
    site = db["site"]
    projects = db["projects"] if admin_view else visible(db["projects"])
    titles = {p["id"]: p["title"] for p in projects}
    project, kinds = None, []
    with st.sidebar:
        avatar = (
            f'<img src="{file_url(site["avatar"])}" alt="">' if site["avatar"]
            else f'<span class="initial">{esc(site["name"][:1])}</span>'
        )
        st.html(
            f'<div class="profile">{avatar}<div><b>{esc(site["name"])}</b><small>{esc(site["role"])}</small></div></div>'
            f'<div class="bio">{esc(site["bio"])}</div>'
        )
        st.divider()

        if admin_view:
            if titles:
                if st.session_state.get("project_id") not in titles:
                    st.session_state["project_id"] = next(iter(titles))
                hidden = {p["id"] for p in projects if p["hidden"]}
                st.selectbox(
                    "편집할 프로젝트", list(titles), key="project_id",
                    format_func=lambda i: titles[i] + (" (숨김)" if i in hidden else ""),
                )
                project = by_id(projects, st.session_state["project_id"])
        else:
            project = by_id(projects, st.query_params.get("project"))
            st.button(
                "홈", icon=":material/home:", width="stretch", key="go_home",
                type="secondary" if project else "primary", on_click=open_project, args=(None,),
            )
            if project:
                st.session_state["visitor_project"] = project["id"]
                st.selectbox(
                    "프로젝트 (Project)", list(titles), format_func=titles.get, key="visitor_project",
                    on_change=lambda: open_project(st.session_state["visitor_project"]),
                )
            if project or st.session_state.get("home_view") == HOME_VIEWS[1]:
                objects = st.pills("오브젝트 (Object)", OBJECT_KINDS, selection_mode="multi", key="f_object")
                envs = st.pills("환경 / 배경 (Environment)", ENV_KINDS, selection_mode="multi", key="f_env")
                kinds = objects + envs

        st.divider()
        if is_admin():
            st.toggle("관리 화면 보기", value=True, key="admin_view", help="끄면 방문자에게 보이는 화면으로 바뀝니다.")
            if st.button("로그아웃", icon=":material/logout:", width="stretch"):
                for key in ("is_admin", "admin_view", "upload_token"):
                    st.session_state.pop(key, None)
                st.rerun()
        else:
            with st.expander("관리자 로그인", icon=":material/lock:"), st.form("login", border=False):
                password = st.text_input("비밀번호", type="password")
                if st.form_submit_button("로그인", width="stretch"):
                    if hmac.compare_digest(password.encode(), admin_password().encode()):
                        st.session_state["is_admin"] = True
                        st.rerun()
                    time.sleep(1)  # 무차별 대입 늦추기
                    st.error("비밀번호가 맞지 않습니다.")
    return project, kinds


# ─────────────────────────────────────────────────────────────────────────────
# 9. 방문자 화면
# ─────────────────────────────────────────────────────────────────────────────


def choose_video(project_id: str, video_id: str) -> None:
    st.session_state["video_choice"][project_id] = video_id


HOME_VIEWS = ["프로젝트", "오브젝트"]


def project_cover(project: dict) -> str:
    """대표 이미지 → 첫 콘티 → 첫 오브젝트 순으로 카드 그림을 정한다."""
    if project["cover"]:
        return project["cover"]
    pictures = [c for v in visible(project["videos"]) for c in v["cuts"]] + visible(project["objects"])
    return pictures[0]["thumb"] if pictures else ""


def project_cards(projects: list[dict]) -> None:
    for row in range(0, len(projects), 3):
        for column, project in zip(st.columns(3), projects[row : row + 3]):
            with column, st.container(border=True, key=f"project_card_{project['id']}"):
                cover = project_cover(project)
                picture = f'<img src="{file_url(cover)}" alt="" loading="lazy">' if cover else '<div class="blank"></div>'
                subtitle = f'<p>{esc(project["subtitle"])}</p>' if project["subtitle"] else ""
                st.html(
                    f'<div class="cover">{picture}</div>'
                    f'<b>{esc(project["title"])}</b>{subtitle}'
                    f'<small>영상 {len(visible(project["videos"]))} · 오브젝트 {len(visible(project["objects"]))}</small>'
                )
                st.button(
                    "프로젝트 보기", key=f"open_{project['id']}", width="stretch",
                    on_click=open_project, args=(project["id"],),
                )


def object_cards(objects: list[dict], sources: dict[str, str] | None = None) -> None:
    """sources: {오브젝트 id: 프로젝트 제목} 을 주면 카드에 출처를 함께 표시"""
    st.html('<div class="cards">' + "".join(
        f'<a href="{file_url(o["image"])}" target="_blank"><img src="{file_url(o["thumb"])}" alt="{esc(o["title"])}" loading="lazy">'
        f'<div><b>{esc(o["title"])}</b><small>{esc(o["kind"])}</small>'
        + (f'<p>{esc(sources[o["id"]])}</p>' if sources else "")
        + (f'<p>{esc(o["note"])}</p>' if o["note"] else "") + "</div></a>"
        for o in objects
    ) + "</div>")


def home_page(db: dict, kinds: list[str]) -> None:
    projects = visible(db["projects"])
    st.subheader("대시보드", anchor=False)
    st.session_state.setdefault("home_view", HOME_VIEWS[0])
    view = st.segmented_control(
        "보기", HOME_VIEWS, key="home_view", label_visibility="collapsed", required=True, width="stretch"
    )

    if view == HOME_VIEWS[0]:
        counts = {kind: sum(p["category"] == kind for p in projects) for kind in PROJECT_KINDS}
        st.session_state.setdefault("home_kind", "전체")
        chosen = st.pills(
            "프로젝트 분류", ["전체", *PROJECT_KINDS], key="home_kind", label_visibility="collapsed", required=True,
            format_func=lambda k: f"{k} {len(projects) if k == '전체' else counts[k]}",
        )
        if not projects:
            st.info("아직 공개된 프로젝트가 없습니다.")
        elif chosen != "전체" and not counts[chosen]:
            st.caption(f"{chosen} 프로젝트가 없습니다.")
        for kind in PROJECT_KINDS:
            group = [p for p in projects if p["category"] == kind]
            if group and chosen in ("전체", kind):
                st.markdown(f"##### {kind}")
                project_cards(group)
        return

    everything = [(o, p["title"]) for p in projects for o in visible(p["objects"])]
    shown = [(o, title) for o, title in everything if not kinds or o["kind"] in kinds]
    if shown:
        object_cards([o for o, _ in shown], {o["id"]: title for o, title in shown})
    else:
        st.caption("선택한 분류에 해당하는 오브젝트가 없습니다." if everything else "등록된 오브젝트가 없습니다.")


def visitor_page(project: dict, kinds: list[str]) -> None:
    videos, all_objects = visible(project["videos"]), visible(project["objects"])
    st.subheader(project["title"], anchor=False)
    if project["subtitle"]:
        st.caption(project["subtitle"])
    st.html('<div class="tags">' + "".join(f"<span>{esc(t)}</span>" for t in [project["category"], *project["tags"]]) + "</div>")

    video = current_video(project, videos)
    if video:
        data = sync_data(project, video)
        player_and_cut(project, video, data)
        cut_strip(key="cut_strip_view", data=data)
    else:
        st.html('<div class="novideo">아직 공개된 영상이 없습니다.</div>')

    video_tab, object_tab, info_tab = st.tabs(["비디오 (Video)", "오브젝트 (Objects)", "추가정보 (Info)"])

    with video_tab:
        if not videos:
            st.caption("등록된 비디오가 없습니다.")
        for row in range(0, len(videos), 3):
            for column, item in zip(st.columns(3), videos[row : row + 3]):
                with column, st.container(border=True, key=f"video_card_{item['id']}"):
                    play(item["source"])
                    st.markdown(f"**{md_escape(item['title'])}**")
                    if item["note"]:
                        st.caption(md_escape(item["note"]))
                    playing = item["id"] == video["id"]
                    st.button(
                        "위 화면에서 보는 중" if playing else "콘티와 함께 보기",
                        key=f"watch_{item['id']}", disabled=playing, width="stretch",
                        on_click=choose_video, args=(project["id"], item["id"]),
                    )

    with object_tab:
        objects = [o for o in all_objects if not kinds or o["kind"] in kinds]
        if objects:
            object_cards(objects)
        else:
            st.caption("선택한 분류에 해당하는 오브젝트가 없습니다." if all_objects else "등록된 오브젝트가 없습니다.")

    with info_tab:
        if project["info_rows"]:
            st.html('<dl class="info">' + "".join(
                f"<dt>{esc(r['label'])}</dt><dd>{esc(r['value'])}</dd>" for r in project["info_rows"]
            ) + "</dl>")
        if project["info_md"]:
            st.markdown(project["info_md"])
        if not project["info_rows"] and not project["info_md"]:
            st.caption("등록된 추가정보가 없습니다.")


def md_escape(value: str) -> str:
    return re.sub(r"([\\`*_{}\[\]()#+\-!|<>~$:])", r"\\\1", value)


# ─────────────────────────────────────────────────────────────────────────────
# 10. 관리자 화면
# ─────────────────────────────────────────────────────────────────────────────

ADMIN_TABS = ["영상 업로드", "마킹 · 콘티", "오브젝트", "추가정보", "프로젝트 · 프로필"]


def admin_page(db: dict, project: dict | None) -> None:
    st.subheader("관리 화면", anchor=False)
    if project is None:
        st.info("프로젝트를 먼저 만들어 주세요.")
        admin_project(db, None)
        return
    st.session_state.setdefault("admin_tab", ADMIN_TABS[0])
    tab = st.segmented_control(
        "관리 메뉴", ADMIN_TABS, key="admin_tab", label_visibility="collapsed", required=True
    )
    st.caption(f"편집 중인 프로젝트: {md_escape(project['title'])}")
    if project["hidden"]:
        st.info("이 프로젝트는 숨김 상태라 방문자에게 보이지 않습니다. '프로젝트 · 프로필'에서 바꿀 수 있습니다.")
    if tab == "영상 업로드":
        admin_videos(project)
    elif tab == "마킹 · 콘티":
        admin_sync(project)
    elif tab == "오브젝트":
        admin_objects(project)
    elif tab == "추가정보":
        admin_info(project)
    else:
        admin_project(db, project)


def visibility_toggle(item: dict, find) -> None:
    """누르는 즉시 저장되는 보이기/숨기기 스위치. find(db) 는 저장할 대상을 찾는 함수."""
    key = f"show_{item['id']}"
    st.session_state[key] = not item["hidden"]

    def save() -> None:
        with edit_db() as db:
            if target := find(db):
                target["hidden"] = not st.session_state[key]

    st.toggle("보이기", key=key, on_change=save, help="끄면 방문자 화면에서 숨겨집니다. 내용은 지워지지 않습니다.")


# ── 영상 업로드 ──────────────────────────────────────────────────────────────


def on_uploaded() -> None:
    """브라우저 업로드가 끝나면 임시 파일을 검증하고 영상으로 등록"""
    info = st.session_state["video_uploader"].uploaded
    if not info or not is_admin():
        return
    name, size = str(info["name"]), int(info["size"])
    temp, extension = upload_temp_path(name, size, str(info["modified"])), extension_of(name)
    if extension not in VIDEO_TYPES or not temp.exists() or temp.stat().st_size != size:
        st.toast("업로드한 파일을 확인하지 못했습니다. 다시 올려 주세요.", icon=":material/error:")
        return
    final = f"{new_id()}.{extension}"
    os.replace(temp, FILES_DIR / final)
    project_id = st.session_state["project_id"]
    video_id = register_video(project_id, Path(name).stem, {"kind": "file", "file": final, "size": size})
    if video_id:
        st.session_state.setdefault("video_choice", {})[project_id] = video_id
        st.toast("영상을 등록했습니다. '마킹 · 콘티'에서 동기화를 설정하세요.", icon=":material/check:")


@st.fragment(run_every=1.0)
def drive_progress(project_id: str) -> None:
    jobs = [j for j in JOBS.values() if j["project_id"] == project_id]
    for job in jobs:
        label = job["title"] or "Google Drive 영상"
        if job["state"] == "running":
            done = job["done"] / 1024**2
            if job["total"]:
                st.progress(min(1.0, job["done"] / job["total"]), f"{label} 가져오는 중 · {done:,.0f} / {job['total'] / 1024**2:,.0f}MB")
            else:
                st.progress(0.0, f"{label} 가져오는 중 · {done:,.0f}MB")
        elif job["state"] == "error":
            st.error(f"{label}: {job['message']}")
            if st.button("닫기", key=f"close_{job['id']}"):
                JOBS.pop(job["id"], None)
                st.rerun()
        else:
            JOBS.pop(job["id"], None)
            st.toast("Google Drive 영상을 등록했습니다.", icon=":material/check:")
            st.rerun()
    if not jobs:
        st.rerun()  # 다른 창에서 작업이 끝난 경우 자동 새로고침을 멈춘다


def admin_videos(project: dict) -> None:
    source = st.radio(
        "등록 방법", ["직접 업로드", "Google Drive 링크", "영상 URL · YouTube"], horizontal=True, key="source_kind"
    )
    if source == "직접 업로드":
        video_uploader(
            key="video_uploader",
            data={"token": upload_token(), "max": MAX_VIDEO_BYTES, "chunk": CHUNK_BYTES},
            on_uploaded_change=on_uploaded,
        )
        st.caption("올리는 동안 이 메뉴에 머물러 주세요. 중간에 끊겨도 같은 파일을 다시 선택하면 이어서 올립니다.")
    elif source == "Google Drive 링크":
        with st.form("drive", clear_on_submit=True):
            url = st.text_input("공유 링크", placeholder="https://drive.google.com/file/d/…/view")
            title = st.text_input("영상 제목", placeholder="비워 두면 파일 이름을 사용합니다")
            st.caption("Drive에서 공유 설정을 '링크가 있는 모든 사용자'로 바꿔 주세요. 서버로 복사해 저장하므로 최대 5GB까지 가능합니다.")
            if st.form_submit_button("가져오기", type="primary"):
                if params := drive_params(url):
                    start_drive_job(project["id"], title, params)
                    st.rerun()
                st.error("Google Drive 파일 링크가 아닙니다. 폴더 링크는 사용할 수 없습니다.")
    else:
        with st.form("url", clear_on_submit=True):
            url = st.text_input("영상 주소", placeholder="https://…/video.mp4 또는 https://youtu.be/…").strip()
            title = st.text_input("영상 제목")
            st.caption("파일을 복사하지 않고 원래 주소에서 재생합니다. YouTube는 '퍼가기 허용' 영상만 재생됩니다.")
            if st.form_submit_button("등록", type="primary"):
                video_id = youtube_id(url)
                if drive_params(url):
                    st.error("Google Drive 링크는 위에서 'Google Drive 링크'를 선택해 등록하세요.")
                elif video_id or re.match(r"https?://[^/]+/\S+", url):
                    if video_id:
                        item = {"kind": "youtube", "url": f"https://www.youtube.com/watch?v={video_id}"}
                    else:
                        item = {"kind": "url", "url": url}
                    register_video(project["id"], title or ("YouTube 영상" if video_id else Path(urlparse(url).path).stem), item)
                    st.rerun()
                else:
                    st.error("http:// 또는 https:// 로 시작하는 영상 주소를 입력하세요.")

    if any(j["project_id"] == project["id"] for j in JOBS.values()):
        drive_progress(project["id"])

    st.markdown(f"##### 등록된 영상 {len(project['videos'])}개")
    if not project["videos"]:
        st.caption("등록된 영상이 없습니다.")
    for index, video in enumerate(project["videos"]):
        with st.container(border=True, key=f"video_card_{video['id']}"):
            left, right = st.columns([1, 2], gap="medium")
            with left:
                play(video["source"])
            with right:
                with st.form(f"video_{video['id']}", border=False):
                    title = st.text_input("제목", video["title"])
                    note = st.text_input("설명", video["note"])
                    if st.form_submit_button("저장"):
                        with edit_db() as db:
                            find_video(db, video["id"]).update(title=title.strip() or video["title"], note=note.strip())
                        st.rerun()
                source = video["source"]
                kind = {"file": "저장된 파일", "url": "외부 주소", "youtube": "YouTube"}[source["kind"]]
                size = f" · {source['size'] / 1024**2:,.1f}MB" if source.get("size") else ""
                st.caption(f"{kind}{size} · 마킹 {len(video['markers'])}개 · 콘티 {len(video['cuts'])}개")
                visibility_toggle(video, lambda db, video_id=video["id"]: find_video(db, video_id))
                with st.container(horizontal=True):
                    if index and st.button("대표 영상으로", key=f"first_{video['id']}", help="방문자에게 가장 먼저 보입니다."):
                        with edit_db() as db:
                            videos = by_id(db["projects"], project["id"])["videos"]
                            videos.sort(key=lambda v: v["id"] != video["id"])
                        st.rerun()
                    with st.popover("삭제", icon=":material/delete:"):
                        st.write("영상과 마킹, 콘티를 모두 삭제합니다. 되돌릴 수 없습니다.")
                        if st.button("영상 삭제", key=f"del_{video['id']}", type="primary"):
                            with edit_db() as db:
                                target = by_id(db["projects"], project["id"])
                                target["videos"] = [v for v in target["videos"] if v["id"] != video["id"]]
                            delete_video_files(video)
                            st.rerun()


# ── 마킹 · 콘티 ──────────────────────────────────────────────────────────────


def on_mark() -> None:
    seconds = st.session_state["mark_bar"].mark
    video_id = st.session_state.get("marking_video")
    if seconds is None or not is_admin():
        return
    with edit_db() as db:
        video = find_video(db, video_id)
        if video is None:
            return
        if any(abs(m - seconds) < 0.05 for m in video["markers"]):
            st.toast("이미 마킹된 위치입니다.", icon=":material/info:")
            return
        video["markers"] = sorted([*video["markers"], round(float(seconds), 2)])
        number = video["markers"].index(round(float(seconds), 2)) + 1
    st.toast(f"마킹 {number} · {format_time(seconds)}", icon=":material/check:")


def admin_sync(project: dict) -> None:
    if not project["videos"]:
        st.info("먼저 '영상 업로드'에서 영상을 등록하세요.")
        return
    titles = {v["id"]: v["title"] for v in project["videos"]}
    ids = list(titles)
    video_id = st.selectbox(
        "영상", ids, index=ids.index(current_video(project, project["videos"])["id"]), format_func=titles.get,
        key=f"sync_video_{project['id']}_{fingerprint(ids)}",
    )
    choose_video(project["id"], video_id)
    st.session_state["marking_video"] = video_id
    video = by_id(project["videos"], video_id)

    data = sync_data(project, video, admin=True)
    player_and_cut(project, video, data)
    mark_bar(key="mark_bar", on_mark_change=on_mark)
    cut_strip(key="cut_strip_view", data=data)

    marks, cuts = len(video["markers"]), len(video["cuts"])
    if marks == cuts and cuts:
        st.success(f"마킹 {marks}개와 콘티 {cuts}개가 순서대로 연결되었습니다.")
    elif marks < cuts:
        st.warning(f"마킹 {marks}개, 콘티 {cuts}개 — 콘티 {marks + 1}번부터는 마킹이 없어 재생 중에 나타나지 않습니다.")
    elif marks > cuts:
        st.warning(f"마킹 {marks}개, 콘티 {cuts}개 — 마킹 {cuts + 1}번부터는 연결할 콘티가 없습니다.")

    left, right = st.columns([2, 5], gap="large")
    with left:
        admin_markers(video)
    with right:
        admin_cuts(video)


def admin_markers(video: dict) -> None:
    st.markdown("##### 재생바 마킹")
    st.caption("영상을 멈추고 '현재 위치에 마킹'을 누르세요. 시각은 표에서 고치거나 행을 추가·삭제할 수 있습니다.")
    frame = pd.DataFrame({
        "번호": pd.Series(range(1, len(video["markers"]) + 1), dtype="Int64"),
        "시각": pd.Series([format_time(m) for m in video["markers"]], dtype="str"),
    })
    with st.form(f"markers_{video['id']}", border=False):
        edited = st.data_editor(
            frame, num_rows="dynamic", hide_index=True, width="stretch", key=f"markers_{video['id']}_{fingerprint(video['markers'])}",
            column_config={
                "번호": st.column_config.NumberColumn(width=60, disabled=True),
                "시각": st.column_config.TextColumn("시각 (분:초)", help="예: 01:23.50"),
            },
        )
        if st.form_submit_button("마킹 저장"):
            try:
                values = sorted({parse_time(v) for v in edited["시각"] if text(v)})
            except ValueError as error:
                st.error(f"시각 형식이 잘못되었습니다: {error} (예: 01:23.50)")
            else:
                with edit_db() as db:
                    find_video(db, video["id"])["markers"] = values
                st.rerun()


def image_table(
    items: list[dict], key: str, kind_field: str, kinds: list[str], can_hide: bool = False
) -> list[dict] | None:
    """콘티/오브젝트 공용 편집 표. 저장을 누르면 정리된 목록, 아니면 None."""
    frame = pd.DataFrame({
        "순서": range(1, len(items) + 1),
        "삭제": False,
        "보이기": [not i.get("hidden", False) for i in items],
        "이미지": [file_url(i["thumb"]) for i in items],
        "제목": [i["title"] for i in items],
        "분류": [i[kind_field] for i in items],
        "설명": [i["note"] for i in items],
    }, index=[i["id"] for i in items])
    with st.form(key, border=False):
        edited = st.data_editor(
            frame, hide_index=True, row_height=64, width="stretch", key=f"{key}_{fingerprint(items)}",
            column_order=[c for c in frame.columns if can_hide or c != "보이기"],
            column_config={
                "순서": st.column_config.NumberColumn(width=60, min_value=0, step=0.1, format="%g", required=True, help="숫자를 바꾸면 그 순서로 정렬됩니다. 2번 앞에 넣으려면 1.5를 입력하세요."),
                "이미지": st.column_config.ImageColumn(width=110),
                "제목": st.column_config.TextColumn(width="medium"),
                "분류": st.column_config.SelectboxColumn(options=kinds, required=True, width=110),
                "설명": st.column_config.TextColumn(width="medium"),
                "삭제": st.column_config.CheckboxColumn(width=60),
                "보이기": st.column_config.CheckboxColumn(width=70, help="끄면 방문자 화면에서 숨겨집니다."),
            },
        )
        if not st.form_submit_button("변경 내용 저장"):
            return None
    result = []
    for item_id, row in edited.sort_values("순서", kind="stable").iterrows():
        if row["삭제"]:
            continue
        item = by_id(items, item_id)
        changed = {**item, "title": text(row["제목"]), kind_field: row["분류"], "note": text(row["설명"])}
        if can_hide:
            changed["hidden"] = not row["보이기"]
        result.append(changed)
    return result


def commit_table(before: list[dict], after: list[dict]) -> None:
    kept = {i["id"] for i in after}
    for item in before:
        if item["id"] not in kept:
            delete_files(item["image"], item["thumb"])


def report_failed(failed: list[str]) -> None:
    if failed:
        st.toast("이미지로 열 수 없는 파일: " + ", ".join(failed), icon=":material/error:")


def admin_cuts(video: dict) -> None:
    st.markdown("##### 콘티 이미지")
    with st.form(f"add_cuts_{video['id']}", clear_on_submit=True, border=False):
        uploads = st.file_uploader("콘티 추가 (여러 장 선택 가능, 파일 이름 순서로 등록)", type=IMAGE_TYPES, accept_multiple_files=True)
        group = st.selectbox("분류", CUT_GROUPS)
        if st.form_submit_button("콘티 추가", type="primary") and uploads:
            saved, failed = store_images(uploads)
            with edit_db() as db:
                find_video(db, video["id"])["cuts"] += [{**item, "group": group, "note": ""} for item in saved]
            report_failed(failed)
            st.rerun()
    if video["cuts"]:
        result = image_table(video["cuts"], f"cuts_{video['id']}", "group", CUT_GROUPS)
        if result is not None:
            with edit_db() as db:
                find_video(db, video["id"])["cuts"] = result
            commit_table(video["cuts"], result)
            st.rerun()


# ── 오브젝트 · 추가정보 · 프로젝트 ───────────────────────────────────────────


def admin_objects(project: dict) -> None:
    kinds = OBJECT_KINDS + ENV_KINDS
    with st.form("add_objects", clear_on_submit=True):
        uploads = st.file_uploader("오브젝트 이미지 추가 (여러 장 선택 가능)", type=IMAGE_TYPES, accept_multiple_files=True)
        kind = st.selectbox("분류", kinds)
        if st.form_submit_button("오브젝트 추가", type="primary") and uploads:
            saved, failed = store_images(uploads)
            with edit_db() as db:
                by_id(db["projects"], project["id"])["objects"] += [{**i, "kind": kind, "note": "", "hidden": False} for i in saved]
            report_failed(failed)
            st.rerun()
    if not project["objects"]:
        st.caption("등록된 오브젝트가 없습니다.")
        return
    result = image_table(project["objects"], f"objects_{project['id']}", "kind", kinds, can_hide=True)
    if result is not None:
        with edit_db() as db:
            by_id(db["projects"], project["id"])["objects"] = result
        commit_table(project["objects"], result)
        st.rerun()


def admin_info(project: dict) -> None:
    rows = project["info_rows"] or [{"label": label, "value": ""} for label in ("제작 연도", "러닝타임", "담당 역할", "사용 툴")]
    with st.form(f"info_{project['id']}"):
        edited = st.data_editor(
            pd.DataFrame(rows, columns=["label", "value"]), num_rows="dynamic", hide_index=True, width="stretch",
            key=f"info_{project['id']}_{fingerprint(rows)}",
            column_config={"label": "항목", "value": "내용"},
        )
        body = st.text_area("상세 설명 (마크다운 사용 가능)", project["info_md"], height=220)
        if st.form_submit_button("저장", type="primary"):
            cleaned = [{"label": text(r["label"]), "value": text(r["value"])} for _, r in edited.iterrows()]
            with edit_db() as db:
                by_id(db["projects"], project["id"]).update(
                    info_rows=[r for r in cleaned if r["label"] and r["value"]], info_md=body.strip()
                )
            st.toast("추가정보를 저장했습니다.", icon=":material/check:")
            st.rerun()


def replace_picture(upload, current: str) -> str:
    """대표 이미지·프로필 사진처럼 한 장만 쓰는 그림 교체. 새 파일이 없거나 잘못되면 그대로 둔다."""
    if not upload:
        return current
    saved, failed = store_images([upload])
    report_failed(failed)
    if not saved:
        return current
    delete_files(saved[0]["image"], current)
    return saved[0]["thumb"]


def go_to_project(project_id: str) -> None:
    st.session_state["next_project_id"] = project_id  # 다음 실행에서 선택 상자에 반영


def admin_project(db: dict, project: dict | None) -> None:
    if db["projects"]:
        with st.container(border=True):
            st.markdown("##### 프로젝트 보이기 / 숨기기")
            for item in db["projects"]:
                left, right = st.columns([4, 1], vertical_alignment="center")
                left.markdown(f"{md_escape(item['title'])} :gray[· {item['category']}]")
                with right:
                    visibility_toggle(item, lambda db, project_id=item["id"]: by_id(db["projects"], project_id))
    if project:
        with st.form(f"project_{project['id']}"):
            st.markdown("##### 현재 프로젝트")
            title = st.text_input("제목", project["title"])
            category = st.radio("분류", PROJECT_KINDS, index=PROJECT_KINDS.index(project["category"]), horizontal=True)
            subtitle = st.text_input("부제", project["subtitle"])
            tags = st.text_input("태그 (쉼표로 구분)", ", ".join(project["tags"]))
            fit = st.radio(
                "콘티 이미지 맞춤", ["contain", "cover"], index=["contain", "cover"].index(project["fit"]), horizontal=True,
                format_func={"contain": "전체 보이기 (남는 곳은 검은 여백)", "cover": "꽉 채우기 (가장자리 잘림)"}.get,
                help="어느 쪽이든 콘티의 표시 크기는 모두 같습니다.",
            )
            cover_file = st.file_uploader("대표 이미지 (홈 화면 카드에 표시, 없으면 첫 콘티를 사용)", type=IMAGE_TYPES)
            if st.form_submit_button("프로젝트 저장", type="primary"):
                cover = replace_picture(cover_file, project["cover"])
                with edit_db() as fresh:
                    by_id(fresh["projects"], project["id"]).update(
                        title=title.strip() or project["title"], subtitle=subtitle.strip(), fit=fit,
                        category=category, cover=cover,
                        tags=[t.strip() for t in tags.split(",") if t.strip()],
                    )
                st.rerun()

    left, right = st.columns(2)
    with left, st.form("new_project", clear_on_submit=True):
        st.markdown("##### 새 프로젝트")
        title = st.text_input("제목")
        category = st.radio("분류", PROJECT_KINDS, horizontal=True)
        if st.form_submit_button("만들기") and title.strip():
            created = new_project(title.strip(), category)
            with edit_db() as fresh:
                fresh["projects"].append(created)
            go_to_project(created["id"])
            st.rerun()
    if project:
        with right, st.container(border=True):
            st.markdown("##### 프로젝트 삭제")
            st.caption("영상, 콘티, 오브젝트가 모두 삭제되며 되돌릴 수 없습니다.")
            with st.popover("현재 프로젝트 삭제", icon=":material/delete:"):
                st.write(f"'{md_escape(project['title'])}' 프로젝트를 삭제할까요?")
                if st.button("프로젝트 삭제", type="primary"):
                    with edit_db() as fresh:
                        fresh["projects"] = [p for p in fresh["projects"] if p["id"] != project["id"]]
                    for video in project["videos"]:
                        delete_video_files(video)
                    commit_table(project["objects"], [])
                    delete_files(project["cover"])
                    st.rerun()

    site = db["site"]
    with st.form("site"):
        st.markdown("##### 사이트 · 프로필")
        site_title = st.text_input("사이트 제목", site["title"])
        name = st.text_input("이름", site["name"])
        role = st.text_input("직함", site["role"])
        bio = st.text_input("소개", site["bio"])
        avatar = st.file_uploader("프로필 사진", type=IMAGE_TYPES)
        if st.form_submit_button("프로필 저장", type="primary"):
            thumb = replace_picture(avatar, site["avatar"])
            with edit_db() as fresh:
                fresh["site"].update(title=site_title.strip(), name=name.strip(), role=role.strip(), bio=bio.strip(), avatar=thumb)
            st.rerun()


# ─────────────────────────────────────────────────────────────────────────────
# 11. 실행
# ─────────────────────────────────────────────────────────────────────────────


def main() -> None:
    db = load_db()
    st.set_page_config(page_title=db["site"]["title"], page_icon=":material/movie:", layout="wide")
    st.session_state.setdefault("video_choice", {})
    if "next_project_id" in st.session_state:
        st.session_state["project_id"] = st.session_state.pop("next_project_id")

    for key in ("project_id", "admin_tab", "home_view", "home_kind"):
        if key in st.session_state:  # 화면을 오가도 선택이 초기화되지 않게 유지
            st.session_state[key] = st.session_state[key]

    admin_view = in_admin_view()
    project, kinds = sidebar(db, admin_view)
    topbar(db["site"], admin_view)
    if admin_view:
        admin_page(db, project)
    elif project:
        visitor_page(project, kinds)
    else:
        home_page(db, kinds)


@asynccontextmanager
async def startup(_app):
    # config.toml 없이도 다크 테마가 적용되도록 기본값만 지정 (직접 설정한 테마가 있으면 그대로 둔다)
    if not any(st_config.is_manually_set(key) for key in DARK_THEME):
        for key, value in DARK_THEME.items():
            st_config.set_option(key, value)
    yield


app = st.App(main, routes=ROUTES, lifespan=startup)

if __name__ == "__main__":
    app.run()
