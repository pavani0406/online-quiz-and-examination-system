"""Online Quiz & Examination System - zero-dependency server (Python 3.8+ standard library only)."""
import csv, hashlib, io, json, random, re, secrets, sqlite3, sys, threading, time, webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

BASE = Path(__file__).parent
DB = str(BASE / "quiz.db")

class ApiError(Exception):
    def __init__(self, msg, code=400): self.msg, self.code = msg, code
class Raw:
    def __init__(self, data, ctype, filename=None): self.data, self.ctype, self.filename = data, ctype, filename

def conn():
    c = sqlite3.connect(DB); c.row_factory = sqlite3.Row; return c
def q(sql, args=(), one=False):
    c = conn()
    try: rows = [dict(r) for r in c.execute(sql, args)]
    finally: c.close()
    return (rows[0] if rows else None) if one else rows
def run(sql, args=()):
    c = conn()
    try:
        with c: return c.execute(sql, args).lastrowid
    finally: c.close()

SCHEMA = """
CREATE TABLE IF NOT EXISTS users (id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT, email TEXT UNIQUE, pw TEXT, salt TEXT, role TEXT, created REAL);
CREATE TABLE IF NOT EXISTS sessions (token TEXT PRIMARY KEY, user_id INTEGER);
CREATE TABLE IF NOT EXISTS exams (id INTEGER PRIMARY KEY AUTOINCREMENT, title TEXT, subject TEXT, description TEXT, duration_min INTEGER,
  pass_percent REAL, negative_marking REAL, shuffle INTEGER, active INTEGER, max_attempts INTEGER);
CREATE TABLE IF NOT EXISTS questions (id INTEGER PRIMARY KEY AUTOINCREMENT, exam_id INTEGER, text TEXT, options TEXT, answer INTEGER,
  marks INTEGER, difficulty TEXT, explanation TEXT);
CREATE TABLE IF NOT EXISTS attempts (id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER, exam_id INTEGER, started REAL, submitted REAL,
  status TEXT, qorder TEXT, answers TEXT, score REAL, total REAL, percent REAL, passed INTEGER, correct INTEGER, wrong INTEGER,
  skipped INTEGER, tab_switches INTEGER DEFAULT 0);
"""

def hash_pw(pw, salt): return hashlib.pbkdf2_hmac("sha256", pw.encode(), salt.encode(), 60000).hex()
def add_user(name, email, pw, role):
    salt = secrets.token_hex(8)
    try: return run("INSERT INTO users (name,email,pw,salt,role,created) VALUES (?,?,?,?,?,?)", (name.strip(), email.lower().strip(), hash_pw(pw, salt), salt, role, time.time()))
    except sqlite3.IntegrityError: raise ApiError("This email is already registered")
def pub(u): return {"id": u["id"], "name": u["name"], "email": u["email"], "role": u["role"]}

def grade(exam, questions, answers):
    score = total = correct = wrong = skipped = 0
    for qu in questions:
        total += qu["marks"]; a = answers.get(str(qu["id"]))
        if a is None: skipped += 1
        elif a == qu["answer"]: score += qu["marks"]; correct += 1
        else: score -= exam["negative_marking"] * qu["marks"]; wrong += 1
    score = max(score, 0); pct = round(score / total * 100, 1) if total else 0
    return dict(score=round(score, 2), total=total, percent=pct, passed=int(pct >= exam["pass_percent"]), correct=correct, wrong=wrong, skipped=skipped)

def exam_questions(eid):
    rows = q("SELECT * FROM questions WHERE exam_id=? ORDER BY id", (eid,))
    for r in rows: r["options"] = json.loads(r["options"])
    return rows

def finalize(att, answers=None, tabs=None):
    exam = q("SELECT * FROM exams WHERE id=?", (att["exam_id"],), one=True)
    answers = answers if answers is not None else json.loads(att["answers"] or "{}")
    g = grade(exam, exam_questions(att["exam_id"]), answers)
    run("UPDATE attempts SET status='submitted', submitted=?, answers=?, score=?, total=?, percent=?, passed=?, correct=?, wrong=?, skipped=?, tab_switches=? WHERE id=?",
        (time.time(), json.dumps(answers), g["score"], g["total"], g["percent"], g["passed"], g["correct"], g["wrong"], g["skipped"],
         tabs if tabs is not None else att["tab_switches"], att["id"]))

# ---------------- auth ----------------
def login(u, m, b, qs):
    r = q("SELECT * FROM users WHERE email=?", ((b.get("email") or "").lower().strip(),), one=True)
    if not r or hash_pw(b.get("password") or "", r["salt"]) != r["pw"]: raise ApiError("Invalid email or password", 401)
    tok = secrets.token_hex(24); run("INSERT INTO sessions (token,user_id) VALUES (?,?)", (tok, r["id"]))
    return {"token": tok, "user": pub(r)}
def register(u, m, b, qs):
    name, email, pw = (b.get("name") or "").strip(), (b.get("email") or "").strip(), b.get("password") or ""
    if len(name) < 2 or "@" not in email or len(pw) < 6: raise ApiError("Enter a name, a valid email and a password of at least 6 characters")
    add_user(name, email, pw, "student"); return login(None, None, {"email": email, "password": pw}, None)
def me(u, m, b, qs): return pub(u)
def logout(u, m, b, qs): run("DELETE FROM sessions WHERE token=?", (u["_tok"],)); return {"ok": True}

# ---------------- student ----------------
def exam_rows(uid=None, only_active=True):
    rows = q("""SELECT e.*, (SELECT COUNT(*) FROM questions WHERE exam_id=e.id) nq,
        (SELECT COALESCE(SUM(marks),0) FROM questions WHERE exam_id=e.id) tm,
        (SELECT COUNT(*) FROM attempts WHERE exam_id=e.id AND status='submitted') attempts,
        (SELECT ROUND(AVG(percent),1) FROM attempts WHERE exam_id=e.id AND status='submitted') avg_percent
        FROM exams e""" + (" WHERE e.active=1" if only_active else "") + " ORDER BY e.id")
    if uid:
        for r in rows:
            r["used"] = q("SELECT COUNT(*) c FROM attempts WHERE user_id=? AND exam_id=? AND status='submitted'", (uid, r["id"]), one=True)["c"]
            r["in_progress"] = bool(q("SELECT id FROM attempts WHERE user_id=? AND exam_id=? AND status='in_progress'", (uid, r["id"])))
            r["best"] = q("SELECT MAX(percent) b FROM attempts WHERE user_id=? AND exam_id=? AND status='submitted'", (uid, r["id"]), one=True)["b"]
    return rows
def exams_student(u, m, b, qs): return exam_rows(u["id"])

def start(u, m, b, qs):
    eid = int(m[1]); exam = q("SELECT * FROM exams WHERE id=? AND active=1", (eid,), one=True)
    if not exam: raise ApiError("Exam not found or not published", 404)
    questions = exam_questions(eid)
    if not questions: raise ApiError("This exam has no questions yet")
    att = q("SELECT * FROM attempts WHERE user_id=? AND exam_id=? AND status='in_progress'", (u["id"], eid), one=True)
    if att and time.time() > att["started"] + exam["duration_min"] * 60 + 5: finalize(att); att = None
    if not att:
        used = q("SELECT COUNT(*) c FROM attempts WHERE user_id=? AND exam_id=? AND status='submitted'", (u["id"], eid), one=True)["c"]
        if used >= exam["max_attempts"]: raise ApiError(f"You have used all {exam['max_attempts']} attempts for this exam")
        order = [x["id"] for x in questions]
        if exam["shuffle"]: random.shuffle(order)
        aid = run("INSERT INTO attempts (user_id,exam_id,started,status,qorder,answers) VALUES (?,?,?,?,?,?)", (u["id"], eid, time.time(), "in_progress", json.dumps(order), "{}"))
        att = q("SELECT * FROM attempts WHERE id=?", (aid,), one=True)
    byid = {x["id"]: x for x in questions}
    qlist = [{"id": i, "text": byid[i]["text"], "options": byid[i]["options"], "marks": byid[i]["marks"], "difficulty": byid[i]["difficulty"]} for i in json.loads(att["qorder"]) if i in byid]
    return {"attempt_id": att["id"], "exam": {k: exam[k] for k in ("title", "subject", "duration_min", "negative_marking", "pass_percent")},
            "remaining": max(0, int(att["started"] + exam["duration_min"] * 60 - time.time())), "questions": qlist,
            "answers": json.loads(att["answers"] or "{}"), "tabs": att["tab_switches"]}

def own_attempt(u, aid):
    a = q("SELECT * FROM attempts WHERE id=?", (aid,), one=True)
    if not a or a["user_id"] != u["id"]: raise ApiError("Attempt not found", 404)
    return a
def expired(a):
    e = q("SELECT duration_min FROM exams WHERE id=?", (a["exam_id"],), one=True)
    return time.time() > a["started"] + e["duration_min"] * 60 + 10
def save(u, m, b, qs):
    a = own_attempt(u, int(m[1]))
    if a["status"] != "in_progress": return {"expired": True, "attempt_id": a["id"]}
    if expired(a): finalize(a, b.get("answers"), b.get("tab_switches")); return {"expired": True, "attempt_id": a["id"]}
    run("UPDATE attempts SET answers=?, tab_switches=? WHERE id=?", (json.dumps(b.get("answers") or {}), int(b.get("tab_switches") or 0), a["id"])); return {"ok": True}
def submit(u, m, b, qs):
    a = own_attempt(u, int(m[1]))
    if a["status"] == "in_progress": finalize(a, b.get("answers") or {}, int(b.get("tab_switches") or 0))
    return {"attempt_id": a["id"]}

def attempt_get(u, m, b, qs):
    a = q("SELECT a.*, u.name student FROM attempts a JOIN users u ON u.id=a.user_id WHERE a.id=?", (int(m[1]),), one=True)
    if not a or (a["user_id"] != u["id"] and u["role"] != "admin"): raise ApiError("Result not found", 404)
    if a["status"] != "submitted": raise ApiError("This attempt is not submitted yet")
    exam = q("SELECT * FROM exams WHERE id=?", (a["exam_id"],), one=True); answers = json.loads(a["answers"] or "{}")
    byid = {x["id"]: x for x in exam_questions(a["exam_id"])}; review = []
    for i in json.loads(a["qorder"]):
        if i not in byid: continue
        x = byid[i]; mine = answers.get(str(i))
        review.append({"id": i, "text": x["text"], "options": x["options"], "answer": x["answer"], "your": mine, "marks": x["marks"], "difficulty": x["difficulty"], "explanation": x["explanation"]})
    a.pop("qorder"); a.pop("answers")
    return {"attempt": a, "exam": exam, "review": review, "time_taken": int(a["submitted"] - a["started"])}

def my_attempts(u, m, b, qs):
    return q("""SELECT a.id, a.score, a.total, a.percent, a.passed, a.submitted, e.title FROM attempts a JOIN exams e ON e.id=a.exam_id
                WHERE a.user_id=? AND a.status='submitted' ORDER BY a.id DESC""", (u["id"],))
def leaderboard(u, m, b, qs):
    eid = qs.get("exam_id", [""])[0]
    sql = """SELECT u.name, COUNT(a.id) attempts, MAX(a.percent) best, ROUND(AVG(a.percent),1) avg FROM attempts a JOIN users u ON u.id=a.user_id
             WHERE a.status='submitted' AND u.role='student'""" + (" AND a.exam_id=?" if eid else "") + " GROUP BY u.id ORDER BY best DESC, avg DESC LIMIT 20"
    return q(sql, (int(eid),) if eid else ())

# ---------------- admin ----------------
def a_stats(u, m, b, qs):
    one = lambda s: q(s, one=True)["c"] or 0
    done = "FROM attempts WHERE status='submitted'"
    return {"students": one("SELECT COUNT(*) c FROM users WHERE role='student'"), "exams": one("SELECT COUNT(*) c FROM exams"),
            "questions": one("SELECT COUNT(*) c FROM questions"), "attempts": one(f"SELECT COUNT(*) c {done}"),
            "avg_percent": round(one(f"SELECT AVG(percent) c {done}"), 1), "pass_rate": round(one(f"SELECT AVG(passed)*100 c {done}"), 1),
            "per_exam": [{"title": e["title"], "attempts": e["attempts"], "avg": e["avg_percent"] or 0} for e in exam_rows(only_active=False)],
            "recent": q("""SELECT a.id, u.name, e.title, a.percent, a.passed, a.submitted FROM attempts a JOIN users u ON u.id=a.user_id JOIN exams e ON e.id=a.exam_id
                           WHERE a.status='submitted' ORDER BY a.id DESC LIMIT 8""")}
def a_exams(u, m, b, qs): return exam_rows(only_active=False)

EXAM_F = ("title", "subject", "description", "duration_min", "pass_percent", "negative_marking", "shuffle", "active", "max_attempts")
def exam_vals(b, cur=None):
    d = dict(cur or {"subject": "", "description": "", "duration_min": 30, "pass_percent": 40, "negative_marking": 0, "shuffle": 1, "active": 1, "max_attempts": 3}); d.update(b)
    if not str(d.get("title", "")).strip(): raise ApiError("Exam title is required")
    try:
        d["duration_min"] = max(1, int(d["duration_min"])); d["pass_percent"] = min(100, max(0, float(d["pass_percent"])))
        d["negative_marking"] = min(1, max(0, float(d["negative_marking"]))); d["max_attempts"] = max(1, int(d["max_attempts"]))
    except (TypeError, ValueError): raise ApiError("Please enter valid numbers")
    d["shuffle"], d["active"] = int(bool(d["shuffle"])), int(bool(d["active"]))
    return tuple(d[k] for k in EXAM_F)
def a_exam_new(u, m, b, qs): return {"id": run(f"INSERT INTO exams ({','.join(EXAM_F)}) VALUES ({','.join('?'*len(EXAM_F))})", exam_vals(b))}
def a_exam_edit(u, m, b, qs):
    cur = q("SELECT * FROM exams WHERE id=?", (int(m[1]),), one=True)
    if not cur: raise ApiError("Exam not found", 404)
    run(f"UPDATE exams SET {','.join(k+'=?' for k in EXAM_F)} WHERE id=?", exam_vals(b, cur) + (cur["id"],)); return {"ok": True}
def a_exam_del(u, m, b, qs):
    i = int(m[1])
    for t in ("questions", "attempts"): run(f"DELETE FROM {t} WHERE exam_id=?", (i,))
    run("DELETE FROM exams WHERE id=?", (i,)); return {"ok": True}
def a_qs(u, m, b, qs):
    exam = q("SELECT * FROM exams WHERE id=?", (int(m[1]),), one=True)
    if not exam: raise ApiError("Exam not found", 404)
    return {"exam": exam, "questions": exam_questions(exam["id"])}
def q_vals(b):
    opts = [str(o).strip() for o in (b.get("options") or []) if str(o).strip()]
    text = str(b.get("text", "")).strip()
    if not text or len(opts) < 2: raise ApiError("Enter the question and at least 2 options")
    try: ans, marks = int(b.get("answer")), max(1, int(b.get("marks") or 1))
    except (TypeError, ValueError): raise ApiError("Select the correct answer")
    if not 0 <= ans < len(opts): raise ApiError("The correct answer must be one of the filled options")
    return text, json.dumps(opts), ans, marks, b.get("difficulty") or "easy", b.get("explanation") or ""
def a_q_new(u, m, b, qs):
    return {"id": run("INSERT INTO questions (exam_id,text,options,answer,marks,difficulty,explanation) VALUES (?,?,?,?,?,?,?)", (int(m[1]),) + q_vals(b))}
def a_q_edit(u, m, b, qs):
    run("UPDATE questions SET text=?,options=?,answer=?,marks=?,difficulty=?,explanation=? WHERE id=?", q_vals(b) + (int(m[1]),)); return {"ok": True}
def a_q_del(u, m, b, qs): run("DELETE FROM questions WHERE id=?", (int(m[1]),)); return {"ok": True}
def a_students(u, m, b, qs):
    return q("""SELECT u.id, u.name, u.email, u.created, (SELECT COUNT(*) FROM attempts WHERE user_id=u.id AND status='submitted') attempts,
                (SELECT ROUND(AVG(percent),1) FROM attempts WHERE user_id=u.id AND status='submitted') avg FROM users u WHERE u.role='student' ORDER BY u.id DESC""")
def a_student_new(u, m, b, qs):
    if len(b.get("password") or "") < 6 or "@" not in (b.get("email") or "") or len((b.get("name") or "").strip()) < 2: raise ApiError("Enter a name, a valid email and a password of at least 6 characters")
    return {"id": add_user(b["name"], b["email"], b["password"], "student")}
def a_student_del(u, m, b, qs):
    i = int(m[1])
    for t in ("attempts", "sessions"): run(f"DELETE FROM {t} WHERE user_id=?", (i,))
    run("DELETE FROM users WHERE id=? AND role='student'", (i,)); return {"ok": True}
def attempts_rows(qs):
    eid = qs.get("exam_id", [""])[0]
    return q("""SELECT a.id, u.name, u.email, e.title, a.score, a.total, a.percent, a.passed, a.correct, a.wrong, a.skipped, a.tab_switches, a.submitted
                FROM attempts a JOIN users u ON u.id=a.user_id JOIN exams e ON e.id=a.exam_id WHERE a.status='submitted'""" + (" AND a.exam_id=?" if eid else "") + " ORDER BY a.id DESC", (int(eid),) if eid else ())
def a_attempts(u, m, b, qs): return attempts_rows(qs)
def a_export(u, m, b, qs):
    rows = attempts_rows(qs); out = io.StringIO(); w = csv.writer(out)
    w.writerow(["Student", "Email", "Exam", "Score", "Total", "Percent", "Result", "Correct", "Wrong", "Skipped", "Tab switches", "Submitted"])
    for r in rows: w.writerow([r["name"], r["email"], r["title"], r["score"], r["total"], r["percent"], "PASS" if r["passed"] else "FAIL", r["correct"], r["wrong"], r["skipped"], r["tab_switches"], time.strftime("%Y-%m-%d %H:%M", time.localtime(r["submitted"]))])
    return Raw(out.getvalue().encode(), "text/csv", "results.csv")

R = [("POST", r"/api/login", None, login), ("POST", r"/api/register", None, register), ("GET", r"/api/me", "any", me), ("POST", r"/api/logout", "any", logout),
 ("GET", r"/api/exams", "any", exams_student), ("POST", r"/api/exams/(\d+)/start", "any", start), ("POST", r"/api/attempts/(\d+)/save", "any", save),
 ("POST", r"/api/attempts/(\d+)/submit", "any", submit), ("GET", r"/api/attempts/(\d+)", "any", attempt_get), ("GET", r"/api/my/attempts", "any", my_attempts),
 ("GET", r"/api/leaderboard", "any", leaderboard), ("GET", r"/api/admin/stats", "admin", a_stats), ("GET", r"/api/admin/exams", "admin", a_exams),
 ("POST", r"/api/admin/exams", "admin", a_exam_new), ("PUT", r"/api/admin/exams/(\d+)", "admin", a_exam_edit), ("DELETE", r"/api/admin/exams/(\d+)", "admin", a_exam_del),
 ("GET", r"/api/admin/exams/(\d+)/questions", "admin", a_qs), ("POST", r"/api/admin/exams/(\d+)/questions", "admin", a_q_new),
 ("PUT", r"/api/admin/questions/(\d+)", "admin", a_q_edit), ("DELETE", r"/api/admin/questions/(\d+)", "admin", a_q_del),
 ("GET", r"/api/admin/students", "admin", a_students), ("POST", r"/api/admin/students", "admin", a_student_new), ("DELETE", r"/api/admin/students/(\d+)", "admin", a_student_del),
 ("GET", r"/api/admin/attempts", "admin", a_attempts), ("GET", r"/api/admin/export", "admin", a_export)]

class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def out(self, code, data, ctype="application/json", fname=None):
        self.send_response(code); self.send_header("Content-Type", ctype); self.send_header("Content-Length", str(len(data)))
        if fname: self.send_header("Content-Disposition", f'attachment; filename="{fname}"')
        self.end_headers(); self.wfile.write(data)
    def handle_any(self, method):
        u = urlparse(self.path); path, qs = u.path, parse_qs(u.query)
        if method == "GET" and not path.startswith("/api/"):
            if path == "/": return self.out(200, (BASE / "static" / "index.html").read_bytes(), "text/html; charset=utf-8")
            return self.out(204 if path == "/favicon.ico" else 404, b"")
        try:
            n = int(self.headers.get("Content-Length", 0))
            try: body = json.loads(self.rfile.read(n)) if n else {}
            except ValueError: raise ApiError("Invalid request")
            for meth, pat, role, fn in R:
                mt = re.fullmatch(pat, path)
                if meth != method or not mt: continue
                user = None
                if role:
                    tok = self.headers.get("Authorization", "")[7:]
                    user = q("SELECT u.* FROM sessions s JOIN users u ON u.id=s.user_id WHERE s.token=?", (tok,), one=True) if tok else None
                    if not user: raise ApiError("Please log in", 401)
                    user["_tok"] = tok
                    if role == "admin" and user["role"] != "admin": raise ApiError("Admin access required", 403)
                res = fn(user, mt, body, qs)
                if isinstance(res, Raw): return self.out(200, res.data, res.ctype, res.filename)
                return self.out(200, json.dumps(res).encode())
            raise ApiError("Not found", 404)
        except ApiError as e: self.out(e.code, json.dumps({"error": e.msg}).encode())
        except Exception as e: self.out(500, json.dumps({"error": "Server error: " + str(e)}).encode())
    do_GET = lambda s: s.handle_any("GET")
    do_POST = lambda s: s.handle_any("POST")
    do_PUT = lambda s: s.handle_any("PUT")
    do_DELETE = lambda s: s.handle_any("DELETE")

# ---------------- sample data ----------------
SEED = {
 ("Python Basics", "Programming", 20, 40, 0.25, "Core Python syntax and data types."): [
  ("Which keyword defines a function in Python?", ["def", "func", "function", "define"], 0, "easy", "Functions are defined with the def keyword."),
  ("What is the output of print(type([]))?", ["<class 'list'>", "<class 'tuple'>", "<class 'dict'>", "<class 'set'>"], 0, "easy", "[] is an empty list."),
  ("Which data type is immutable?", ["list", "dict", "tuple", "set"], 2, "easy", "Tuples cannot be changed after creation."),
  ("What does len('quiz') return?", ["3", "4", "5", "Error"], 1, "easy", "The string has 4 characters."),
  ("Which operator performs floor division?", ["/", "//", "%", "**"], 1, "medium", "// divides and rounds down."),
  ("How do you start a single-line comment?", ["//", "/*", "#", "--"], 2, "easy", "Python comments start with #."),
  ("What is 2 ** 3?", ["6", "8", "9", "5"], 1, "easy", "** is exponentiation: 2 x 2 x 2 = 8."),
  ("Which list method adds an item at the end?", ["add", "insert", "append", "push"], 2, "medium", "append() adds one item to the end.")],
 ("Data Structures & Algorithms", "Computer Science", 30, 50, 0.25, "Complexity, stacks, queues, trees and sorting."): [
  ("Time complexity of binary search?", ["O(n)", "O(log n)", "O(n log n)", "O(1)"], 1, "easy", "Each step halves the search space."),
  ("Which structure follows LIFO?", ["Queue", "Stack", "Array", "Graph"], 1, "easy", "Last In, First Out is a stack."),
  ("Which is NOT a linear data structure?", ["Array", "Linked list", "Tree", "Queue"], 2, "medium", "Trees are hierarchical."),
  ("Worst-case time complexity of quicksort?", ["O(n log n)", "O(n)", "O(n^2)", "O(log n)"], 2, "hard", "A bad pivot choice gives O(n^2)."),
  ("BFS traversal uses which structure?", ["Stack", "Queue", "Heap", "Tree"], 1, "medium", "BFS explores level by level with a queue."),
  ("In-order traversal of a BST gives?", ["Random order", "Sorted order", "Reverse order", "Level order"], 1, "medium", "Left, root, right visits keys in sorted order."),
  ("Average lookup time in a hash table?", ["O(1)", "O(n)", "O(log n)", "O(n^2)"], 0, "medium", "Hashing gives constant-time average lookup."),
  ("Which sorting algorithm is stable?", ["Quick sort", "Heap sort", "Merge sort", "Selection sort"], 2, "hard", "Merge sort keeps equal elements in order.")],
 ("Web Development Fundamentals", "Web", 15, 50, 0, "HTML, CSS, JavaScript and HTTP basics."): [
  ("HTML stands for?", ["Hyper Text Markup Language", "High Text Machine Language", "Hyperlinks and Text Markup Language", "Home Tool Markup Language"], 0, "easy", "HyperText Markup Language."),
  ("Which CSS property changes text colour?", ["font-color", "text-color", "color", "foreground"], 2, "easy", "Use the color property."),
  ("Which HTTP method is used to create a resource?", ["GET", "POST", "DELETE", "HEAD"], 1, "easy", "POST sends data to create something new."),
  ("Which is NOT a JavaScript data type?", ["String", "Boolean", "Float", "Undefined"], 2, "medium", "JavaScript uses Number, not Float."),
  ("HTTP status code for 'Not Found'?", ["200", "301", "404", "500"], 2, "easy", "404 means the resource was not found."),
  ("Which tag loads a JavaScript file?", ["<link>", "<script>", "<style>", "<js>"], 1, "easy", "<script src=...> loads JavaScript.")],
 ("General Aptitude", "Aptitude", 15, 40, 0.25, "Quick maths and reasoning."): [
  ("What is 15% of 200?", ["20", "25", "30", "35"], 2, "easy", "200 x 0.15 = 30."),
  ("Next number: 2, 4, 8, 16, ?", ["24", "32", "30", "20"], 1, "easy", "Each number doubles."),
  ("A train at 60 km/h covers 150 km in?", ["2 h", "2.5 h", "3 h", "2.25 h"], 1, "medium", "150 / 60 = 2.5 hours."),
  ("True or False: the average of 10, 20 and 30 is 20.", ["True", "False"], 0, "easy", "(10+20+30)/3 = 20."),
  ("If 5 pens cost 50, what do 8 pens cost?", ["70", "80", "90", "100"], 1, "easy", "One pen costs 10, so 8 cost 80."),
  ("Simple interest on 1000 at 10% for 2 years?", ["100", "200", "300", "150"], 1, "medium", "SI = 1000 x 10 x 2 / 100 = 200.")]}

def seed():
    if q("SELECT id FROM users LIMIT 1"): return
    add_user("Admin", "admin@quiz.com", "admin123", "admin")
    sids = [add_user(n, e, "student123", "student") for n, e in [("Demo Student", "student@quiz.com"), ("Anitha Reddy", "anitha@quiz.com"),
            ("Ravi Kumar", "ravi@quiz.com"), ("Sneha Rao", "sneha@quiz.com"), ("Karthik Varma", "karthik@quiz.com")]]
    eids = []
    for (title, subj, dur, passp, neg, desc), qs in SEED.items():
        eid = run(f"INSERT INTO exams ({','.join(EXAM_F)}) VALUES ({','.join('?'*len(EXAM_F))})", (title, subj, desc, dur, passp, neg, 1, 1, 3)); eids.append(eid)
        for text, opts, ans, diff, expl in qs:
            run("INSERT INTO questions (exam_id,text,options,answer,marks,difficulty,explanation) VALUES (?,?,?,?,?,?,?)", (eid, text, json.dumps(opts), ans, 2 if diff == "hard" else 1, diff, expl))
    rnd = random.Random(7)
    for sid in sids[1:]:
        for eid in eids:
            if rnd.random() < .25: continue
            exam = q("SELECT * FROM exams WHERE id=?", (eid,), one=True); questions = exam_questions(eid); skill = rnd.uniform(.4, .95)
            ans = {str(x["id"]): (x["answer"] if rnd.random() < skill else rnd.randrange(len(x["options"]))) for x in questions if rnd.random() < .95}
            t0 = time.time() - rnd.randint(1, 20) * 86400
            aid = run("INSERT INTO attempts (user_id,exam_id,started,status,qorder,answers,tab_switches) VALUES (?,?,?,?,?,?,?)", (sid, eid, t0, "in_progress", json.dumps([x["id"] for x in questions]), "{}", rnd.choice([0, 0, 0, 1, 3])))
            finalize(q("SELECT * FROM attempts WHERE id=?", (aid,), one=True), ans)
            run("UPDATE attempts SET started=?, submitted=? WHERE id=?", (t0, t0 + rnd.randint(300, exam["duration_min"] * 55), aid))

if __name__ == "__main__":
    c = conn(); c.executescript(SCHEMA); c.close(); seed()
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 8003
    for p in range(port, port + 10):
        try: srv = ThreadingHTTPServer(("127.0.0.1", p), H); break
        except OSError: continue
    else: sys.exit("No free port found")
    url = f"http://127.0.0.1:{p}"
    print(f"\n  Quiz & Examination System running at {url}\n  Admin:   admin@quiz.com / admin123\n  Student: student@quiz.com / student123\n  Press Ctrl+C to stop.\n")
    threading.Timer(1, lambda: webbrowser.open(url)).start()
    try: srv.serve_forever()
    except KeyboardInterrupt: print("\nStopped.")
