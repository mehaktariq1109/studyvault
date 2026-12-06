
from flask import (
    Flask, render_template, request, session, g, abort,
    redirect, url_for, flash, send_from_directory
)
from werkzeug.security import generate_password_hash, check_password_hash
from werkzeug.utils import secure_filename
from urllib.parse import urlparse, parse_qs
from datetime import datetime
from functools import wraps
import sqlite3
import secrets
import hmac
import time
import os
import re

app = Flask(__name__)

# Project folders (absolute, so the app works from any directory)
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
UPLOAD_FOLDER = os.path.join(BASE_DIR, "uploads")
DATABASE = os.path.join(BASE_DIR, "database.db")
SECRET_FILE = os.path.join(BASE_DIR, ".secret")

app.config["MAX_CONTENT_LENGTH"] = 30 * 1024 * 1024
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"

ALLOWED_EXTENSIONS = {
    "pdf", "doc", "docx", "ppt", "pptx",
    "txt", "png", "jpg", "jpeg"
}

# First bytes every real file of that type starts with.
# docx/pptx are zip files, so this only proves "it is a zip".
FILE_SIGNATURES = {
    "pdf": [b"%PDF"],
    "png": [b"\x89PNG"],
    "jpg": [b"\xff\xd8\xff"],
    "jpeg": [b"\xff\xd8\xff"],
    "docx": [b"PK\x03\x04"],
    "pptx": [b"PK\x03\x04"],
    "doc": [b"\xd0\xcf\x11\xe0"],
    "ppt": [b"\xd0\xcf\x11\xe0"],
}

# Only study sites can be shared as links
ALLOWED_LINK_HOSTS = {
    "youtube.com", "www.youtube.com", "m.youtube.com", "youtu.be",
    "drive.google.com", "docs.google.com",
    "nptel.ac.in", "onlinecourses.nptel.ac.in",
}

# Submissions containing these words are refused (whole words only)
BLOCKED_WORDS = {
    "porn", "xxx", "nude", "nudes", "fuck", "shit", "bitch",
    "casino", "betting", "onlyfans",
}

CATEGORIES = [
    "Notes",
    "PYQ",
    "Assignments",
    "Presentations",
    "Lectures",
    "YouTube Playlist",
    "Other"
]

CATEGORY_ICONS = {
    "Notes": "ph-notebook",
    "PYQ": "ph-exam",
    "Assignments": "ph-clipboard-text",
    "Presentations": "ph-presentation",
    "Lectures": "ph-video",
    "YouTube Playlist": "ph-youtube-logo",
    "Other": "ph-file",
}

MAX_PENDING_PER_IP = 10

os.makedirs(UPLOAD_FOLDER, exist_ok=True)


# Secret key: env variable, or a .secret file created once
def load_secret_key():
    key = os.environ.get("STUDYVAULT_SECRET")
    if key:
        return key
    if not os.path.exists(SECRET_FILE):
        with open(SECRET_FILE, "w") as f:
            f.write(secrets.token_hex(32))
    with open(SECRET_FILE) as f:
        return f.read().strip()


app.secret_key = load_secret_key()

# Admin password comes from the STUDYVAULT_ADMIN_PASSWORD env variable
_admin_password = os.environ.get("STUDYVAULT_ADMIN_PASSWORD")
ADMIN_PASSWORD_HASH = (
    generate_password_hash(_admin_password) if _admin_password else None
)
if not ADMIN_PASSWORD_HASH:
    print("WARNING: set STUDYVAULT_ADMIN_PASSWORD to enable the admin panel.")

# Failed admin logins per IP: {ip: (count, first_failure_time)}
LOGIN_FAILS = {}


# Connect to database (one connection per request)
def get_db():
    db = getattr(g, "_database", None)
    if db is None:
        db = g._database = sqlite3.connect(DATABASE)
        db.row_factory = sqlite3.Row
    return db


@app.teardown_appcontext
def close_db(exception):
    db = getattr(g, "_database", None)
    if db is not None:
        db.close()


def now_iso():
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


# Create database table and add any new columns
def create_database():
    db = get_db()

    db.execute("""
        CREATE TABLE IF NOT EXISTS materials (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            semester INTEGER,
            subject TEXT,
            title TEXT,
            category TEXT,
            filename TEXT,
            original_filename TEXT,
            description TEXT,
            upload_date TEXT
        )
    """)

    new_columns = {
        "kind": "TEXT DEFAULT 'file'",
        "url": "TEXT",
        "status": "TEXT DEFAULT 'pending'",
        "reject_reason": "TEXT",
        "uploader_name": "TEXT",
        "uploader_ip": "TEXT",
        "created_at": "TEXT",
        "reviewed_at": "TEXT",
    }

    existing = [row["name"] for row in db.execute("PRAGMA table_info(materials)")]

    for name, column_type in new_columns.items():
        if name not in existing:
            db.execute(f"ALTER TABLE materials ADD COLUMN {name} {column_type}")

            # Rows from before moderation existed were already public
            if name == "status":
                db.execute("UPDATE materials SET status = 'approved'")

    # Convert old dd-mm-yyyy dates into ISO dates
    old_rows = db.execute(
        "SELECT id, upload_date FROM materials WHERE created_at IS NULL"
    ).fetchall()

    for row in old_rows:
        try:
            date = datetime.strptime(row["upload_date"], "%d-%m-%Y")
            created = date.strftime("%Y-%m-%d 00:00:00")
        except (TypeError, ValueError):
            created = now_iso()
        db.execute(
            "UPDATE materials SET created_at = ? WHERE id = ?",
            (created, row["id"])
        )

    db.commit()


with app.app_context():
    create_database()


# Check allowed file types
def allowed_file(filename):
    return (
        "." in filename
        and filename.rsplit(".", 1)[1].lower()
        in ALLOWED_EXTENSIONS
    )


# Check the file really is what its extension says
def file_looks_real(file, extension):
    head = file.stream.read(2048)
    file.stream.seek(0)

    if extension == "txt":
        return b"\x00" not in head

    return any(head.startswith(sig) for sig in FILE_SIGNATURES[extension])


# Check a shared link points to an allowed study site
def allowed_link(url):
    parts = urlparse(url)
    return parts.scheme == "https" and parts.hostname in ALLOWED_LINK_HOSTS


def has_blocked_word(*texts):
    words = set(re.findall(r"[a-z]+", " ".join(texts).lower()))
    return bool(words & BLOCKED_WORDS)


# Turn a YouTube link into an embeddable player URL (or None)
def youtube_embed(url):
    if not url:
        return None

    parts = urlparse(url)
    query = parse_qs(parts.query)
    base = "https://www.youtube-nocookie.com/embed/"

    if parts.hostname not in ALLOWED_LINK_HOSTS or "youtu" not in parts.hostname:
        return None

    if "list" in query:
        return base + "videoseries?list=" + query["list"][0]

    if parts.hostname == "youtu.be":
        return base + parts.path.lstrip("/")

    if "v" in query:
        return base + query["v"][0]

    return None


def is_image(filename):
    return (filename or "").lower().endswith((".png", ".jpg", ".jpeg"))


# Show "2026-12-05 10:30:00" as "5 Dec 2026"
@app.template_filter("nice_date")
def nice_date(value):
    try:
        date = datetime.strptime(value, "%Y-%m-%d %H:%M:%S")
        return f"{date.day} {date.strftime('%b %Y')}"
    except (TypeError, ValueError):
        return value or ""


# CSRF protection: every POST form must send back the session token
def csrf_token():
    if "csrf_token" not in session:
        session["csrf_token"] = secrets.token_urlsafe(32)
    return session["csrf_token"]


@app.before_request
def check_csrf():
    if request.method == "POST":
        sent = request.form.get("csrf_token", "")
        if not hmac.compare_digest(sent, session.get("csrf_token", "")):
            abort(400)


def is_admin():
    return session.get("admin") is True


# Values every template can use
@app.context_processor
def template_globals():
    pending = 0
    if is_admin():
        pending = get_db().execute(
            "SELECT COUNT(*) FROM materials WHERE status = 'pending'"
        ).fetchone()[0]

    return {
        "csrf_token": csrf_token,
        "is_admin": is_admin(),
        "pending_count": pending,
        "category_icons": CATEGORY_ICONS,
        "youtube_embed": youtube_embed,
        "is_image": is_image,
    }


# Only logged-in admins can open these pages
def login_required(view):
    @wraps(view)
    def wrapped(*args, **kwargs):
        if not is_admin():
            return redirect(url_for("admin_login", next=request.path))
        return view(*args, **kwargs)
    return wrapped


def get_material(material_id):
    material = get_db().execute(
        "SELECT * FROM materials WHERE id = ?",
        (material_id,)
    ).fetchone()

    if material is None:
        abort(404)

    return material


def delete_stored_file(material):
    if material["kind"] == "file" and material["filename"]:
        path = os.path.join(UPLOAD_FOLDER, material["filename"])
        if os.path.exists(path):
            os.remove(path)


# Homepage
@app.route("/")
def home():

    db = get_db()

    total = db.execute(
        "SELECT COUNT(*) FROM materials WHERE status = 'approved'"
    ).fetchone()[0]

    recent = db.execute(
        "SELECT * FROM materials WHERE status = 'approved' "
        "ORDER BY created_at DESC LIMIT 6"
    ).fetchall()

    counts = db.execute(
        "SELECT semester, COUNT(*) AS total FROM materials "
        "WHERE status = 'approved' GROUP BY semester"
    ).fetchall()

    semester_counts = {
        row["semester"]: row["total"]
        for row in counts
    }

    return render_template(
        "index.html",
        total=total,
        recent=recent,
        semester_counts=semester_counts
    )


# Semester page with search and filters
@app.route("/semester/<int:number>")
def semester(number):

    if number < 1 or number > 8:
        abort(404)

    search = request.args.get("q", "").strip()
    subject = request.args.get("subject", "").strip()
    category = request.args.get("category", "").strip()

    sql = """
        SELECT * FROM materials
        WHERE semester = ? AND status = 'approved'
        AND (title LIKE ? OR subject LIKE ?
             OR category LIKE ? OR description LIKE ?)
    """
    like = "%" + search + "%"
    params = [number, like, like, like, like]

    if subject:
        sql += " AND subject = ?"
        params.append(subject)

    if category:
        sql += " AND category = ?"
        params.append(category)

    sql += " ORDER BY subject, title"

    db = get_db()

    materials = db.execute(sql, params).fetchall()

    subjects = db.execute(
        "SELECT DISTINCT subject FROM materials "
        "WHERE semester = ? AND status = 'approved' ORDER BY subject",
        (number,)
    ).fetchall()

    return render_template(
        "semester.html",
        number=number,
        materials=materials,
        subjects=[row["subject"] for row in subjects],
        categories=CATEGORIES,
        q=search,
        subject=subject,
        category=category
    )


# Check a submission, return an error message or None
def check_submission(form, file, editing=False):

    semester_number = form.get("semester", type=int)
    subject = form.get("subject", "").strip()
    title = form.get("title", "").strip()
    category = form.get("category", "")
    description = form.get("description", "").strip()
    kind = form.get("kind", "file")
    url = form.get("url", "").strip()

    if not semester_number or not 1 <= semester_number <= 8:
        return "Select a valid semester."

    if not subject or not title:
        return "Enter subject and material title."

    if len(subject) > 80 or len(title) > 120 or len(description) > 500:
        return "Subject, title or description is too long."

    if category not in CATEGORIES:
        return "Select a valid category."

    if has_blocked_word(title, subject, description, form.get("uploader_name", "")):
        return "Please keep submissions to study material only."

    if kind == "link":
        if not allowed_link(url):
            return ("Links must be https and from YouTube, "
                    "Google Drive/Docs or NPTEL.")

    elif not editing:
        if not file or file.filename == "":
            return "Please select a file."

        if not allowed_file(file.filename):
            return "This file type is not supported."

        extension = file.filename.rsplit(".", 1)[1].lower()
        if not file_looks_real(file, extension):
            return "This file looks damaged or is not really a ." + extension + " file."

    return None


# Upload material (goes to the review queue)
@app.route("/upload", methods=["GET", "POST"])
def upload():

    if request.method == "POST":

        form = request.form
        file = request.files.get("material")
        kind = "link" if form.get("kind") == "link" else "file"
        ip = request.remote_addr

        db = get_db()

        pending = db.execute(
            "SELECT COUNT(*) FROM materials "
            "WHERE status = 'pending' AND uploader_ip = ?",
            (ip,)
        ).fetchone()[0]

        error = check_submission(form, file)

        if pending >= MAX_PENDING_PER_IP:
            error = "You have too many items waiting for review. Try again later."

        if error:
            flash(error, "error")
            return render_template(
                "upload.html", categories=CATEGORIES, form=form, mode="upload"
            )

        unique_name = None
        original_name = None

        if kind == "file":
            original_name = file.filename
            extension = original_name.rsplit(".", 1)[1].lower()
            safe_name = secure_filename(original_name)

            # secure_filename can return "" for non-English names
            if not safe_name.lower().endswith("." + extension):
                safe_name = "file." + extension

            unique_name = (
                datetime.now().strftime("%Y%m%d%H%M%S%f")
                + "_" + safe_name
            )

            file.save(os.path.join(UPLOAD_FOLDER, unique_name))

        db.execute("""
            INSERT INTO materials
            (semester, subject, title, category, filename,
             original_filename, description, upload_date,
             kind, url, status, uploader_name, uploader_ip, created_at)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'pending', ?, ?, ?)
        """, (
            form.get("semester", type=int),
            form.get("subject", "").strip(),
            form.get("title", "").strip(),
            form.get("category"),
            unique_name,
            original_name,
            form.get("description", "").strip(),
            datetime.now().strftime("%d-%m-%Y"),
            kind,
            form.get("url", "").strip() if kind == "link" else None,
            form.get("uploader_name", "").strip()[:60],
            ip,
            now_iso()
        ))

        db.commit()

        flash("Thanks! Your material will appear after an admin reviews it.", "success")

        return redirect(
            url_for("semester", number=form.get("semester", type=int))
        )

    form = {"semester": request.args.get("semester", "")}

    return render_template(
        "upload.html", categories=CATEGORIES, form=form, mode="upload"
    )


# Open material (pending files are only visible to the admin)
@app.route("/file/<int:material_id>")
def open_file(material_id):

    material = get_material(material_id)

    if material["status"] != "approved" and not is_admin():
        abort(404)

    if material["kind"] == "link":
        return redirect(material["url"])

    return send_from_directory(
        UPLOAD_FOLDER,
        material["filename"],
        as_attachment=False
    )


# Download material
@app.route("/download/<int:material_id>")
def download_file(material_id):

    material = get_material(material_id)

    if material["kind"] != "file":
        abort(404)

    if material["status"] != "approved" and not is_admin():
        abort(404)

    return send_from_directory(
        UPLOAD_FOLDER,
        material["filename"],
        as_attachment=True,
        download_name=material["original_filename"]
    )


# Admin login
@app.route("/admin/login", methods=["GET", "POST"])
def admin_login():

    if is_admin():
        return redirect(url_for("admin"))

    if request.method == "POST" and ADMIN_PASSWORD_HASH:

        ip = request.remote_addr
        count, first = LOGIN_FAILS.get(ip, (0, time.time()))

        # Forget failures after 15 minutes
        if time.time() - first > 15 * 60:
            count, first = 0, time.time()

        if count >= 5:
            flash("Too many wrong attempts. Wait 15 minutes.", "error")

        elif check_password_hash(ADMIN_PASSWORD_HASH, request.form.get("password", "")):
            LOGIN_FAILS.pop(ip, None)
            session.clear()
            session["admin"] = True

            next_page = request.args.get("next", "")
            if next_page.startswith("/") and not next_page.startswith("//"):
                return redirect(next_page)
            return redirect(url_for("admin"))

        else:
            LOGIN_FAILS[ip] = (count + 1, first)
            flash("Wrong password.", "error")

    return render_template(
        "admin.html", configured=bool(ADMIN_PASSWORD_HASH)
    )


@app.route("/admin/logout", methods=["POST"])
def admin_logout():
    session.clear()
    flash("Logged out.", "success")
    return redirect(url_for("home"))


# Admin review queue
@app.route("/admin")
@login_required
def admin():

    status = request.args.get("status", "pending")
    if status not in ("pending", "approved", "rejected"):
        status = "pending"

    db = get_db()

    materials = db.execute(
        "SELECT * FROM materials WHERE status = ? ORDER BY created_at DESC",
        (status,)
    ).fetchall()

    counts = {
        row["status"]: row["total"]
        for row in db.execute(
            "SELECT status, COUNT(*) AS total FROM materials GROUP BY status"
        )
    }

    return render_template(
        "admin.html",
        materials=materials,
        status=status,
        counts=counts
    )


@app.route("/admin/<int:material_id>/approve", methods=["POST"])
@login_required
def admin_approve(material_id):
    get_material(material_id)

    db = get_db()
    db.execute(
        "UPDATE materials SET status = 'approved', reviewed_at = ? WHERE id = ?",
        (now_iso(), material_id)
    )
    db.commit()

    flash("Approved. It is now public.", "success")
    return redirect(request.referrer or url_for("admin"))


@app.route("/admin/<int:material_id>/reject", methods=["POST"])
@login_required
def admin_reject(material_id):
    material = get_material(material_id)

    # Rejected files are removed from disk, only the record is kept
    delete_stored_file(material)

    db = get_db()
    db.execute(
        "UPDATE materials SET status = 'rejected', reject_reason = ?, "
        "reviewed_at = ?, filename = NULL WHERE id = ?",
        (request.form.get("reason", "").strip()[:200], now_iso(), material_id)
    )
    db.commit()

    flash("Rejected.", "success")
    return redirect(request.referrer or url_for("admin"))


@app.route("/admin/<int:material_id>/delete", methods=["POST"])
@login_required
def admin_delete(material_id):
    material = get_material(material_id)

    delete_stored_file(material)

    db = get_db()
    db.execute("DELETE FROM materials WHERE id = ?", (material_id,))
    db.commit()

    flash("Material deleted.", "success")
    return redirect(url_for("admin", status=material["status"]))


# Edit details of a material (the file itself stays the same)
@app.route("/admin/<int:material_id>/edit", methods=["GET", "POST"])
@login_required
def admin_edit(material_id):
    material = get_material(material_id)

    if request.method == "POST":
        form = request.form.copy()
        form["kind"] = material["kind"]

        error = check_submission(form, None, editing=True)

        if error:
            flash(error, "error")
            return render_template(
                "upload.html", categories=CATEGORIES, form=form,
                mode="edit", material=material
            )

        db = get_db()
        db.execute("""
            UPDATE materials
            SET semester = ?, subject = ?, title = ?, category = ?,
                description = ?, url = ?
            WHERE id = ?
        """, (
            form.get("semester", type=int),
            form.get("subject", "").strip(),
            form.get("title", "").strip(),
            form.get("category"),
            form.get("description", "").strip(),
            form.get("url", "").strip() if material["kind"] == "link" else None,
            material_id
        ))
        db.commit()

        flash("Changes saved.", "success")
        return redirect(url_for("admin", status=material["status"]))

    return render_template(
        "upload.html", categories=CATEGORIES, form=dict(material),
        mode="edit", material=material
    )


# Remove records whose file is missing from the uploads folder
@app.route("/admin/cleanup", methods=["POST"])
@login_required
def admin_cleanup():
    db = get_db()

    rows = db.execute(
        "SELECT id, filename FROM materials "
        "WHERE kind = 'file' AND status != 'rejected'"
    ).fetchall()

    removed = 0
    for row in rows:
        if not row["filename"] or not os.path.exists(
            os.path.join(UPLOAD_FOLDER, row["filename"])
        ):
            db.execute("DELETE FROM materials WHERE id = ?", (row["id"],))
            removed += 1

    db.commit()

    flash(f"Removed {removed} broken record(s).", "success")
    return redirect(url_for("admin"))


# Friendly error pages
@app.errorhandler(404)
def not_found(error):
    return render_template("base.html", not_found=True), 404


@app.errorhandler(413)
def too_large(error):
    flash("That file is larger than 30 MB.", "error")
    return redirect(url_for("upload"))


# Start application
if __name__ == "__main__":
    app.run(debug=True)
