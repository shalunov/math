#!/usr/bin/env python3
"""Verify this source with the pinned upstream and stock Lean executables."""
import concurrent.futures as pool
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
reports = ROOT / "checks"
reports.mkdir(exist_ok=True)
mathlib = Path(sys.argv[1] if len(sys.argv) > 1 else ".lake/packages/mathlib").resolve()
deps = mathlib / ".lake/packages" if len(sys.argv) > 1 else mathlib.parent
compiler = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
upstream = "56a005855ea17e0b0958f73ec801ae140b0a1679"
tex = "395ec5e941b87bc9518e587fc37d7efeff5bd74b"

def read(*cmd):
    return subprocess.check_output(cmd, text=True).strip()

def require(test, message):
    if not test:
        raise SystemExit(message)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

packages = json.loads(Path("lake-manifest.json").read_text())["packages"]
libpaths = []
with (reports / "pins.txt").open("w") as log:
    print(read("lean", "--version"), file=log)
    require(read("lean", "--githash") == compiler, "wrong Lean compiler")
    actual = read("git", "hash-object", "source/cube-root-learning.tex")
    require(actual == tex, "wrong TeX blob")
    print("TeX git blob", actual, file=log)
    for p in packages:
        name = p["name"]
        path = mathlib if name == "mathlib" else deps / name
        rev = read("git", "-C", path, "rev-parse", "HEAD")
        require(rev == p["rev"] and (name != "mathlib" or rev == upstream), name)
        require(not read("git", "-C", path, "status", "--porcelain", "--untracked-files=no"),
                "modified tracked dependency files in " + name)
        print(name, rev, "tracked files clean", file=log)
        libpaths.append(str(path / ".lake/build/lib/lean"))
    print("compiler path", read("which", "lean"), file=log)
    print("checker path", read("which", "leanchecker"), file=log)

files = sorted(Path(".").glob("*.lean")) + sorted(Path("Solution").glob("*.lean"))
hashes = {str(p):digest(p) for p in files}
source_hash = "".join(f"{h}  {p}\n" for p,h in hashes.items())
expected = Path("source.sha256")
require(expected.read_text() == source_hash, "source fingerprint mismatch")
pattern = re.compile(r'\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|run_cmd|run_elab|extern)\b')
for p in files:
    require(not pattern.search(p.read_text()), "restricted token in " + str(p))

def mod(p):
    return str(p.with_suffix("")).replace("/", ".")

sources = {mod(p):p for p in files}
imports = {name: {i for i in re.findall(r"^import ([\w.]+)", p.read_text(), re.M)
                  if i in sources} for name,p in sources.items()}
work = Path(tempfile.mkdtemp(prefix="verify-", dir=ROOT))
(work / "Solution").mkdir()
env = dict(os.environ, LEAN_NUM_THREADS="1",
           LEAN_PATH=os.pathsep.join([str(work)] + libpaths + [read("lean", "--print-libdir")]))
print("Clean build directory", work, flush=True)

def run(cmd, log):
    start = time.monotonic()
    with log.open("w") as out:
        print("$ " + shlex.join(cmd), file=out, flush=True)
        status = subprocess.call(cmd, stdout=out, stderr=subprocess.STDOUT, env=env)
        print("exit", status, f"{time.monotonic()-start:.2f}s", file=out)
    require(status == 0, "see " + str(log))

def build(name):
    p = sources[name]
    cmd = ["lean", "-t0", "-j2", "-o", str((work / p).with_suffix(".olean")), str(p)]
    log = reports / (name + ".log")
    run(cmd, log)
    print(name, log.read_text().splitlines()[-1], flush=True)

waiting, complete, tasks = set(sources), set(), {}
with pool.ThreadPoolExecutor(3) as executor:
    while waiting or tasks:
        for name in sorted(waiting):
            if imports[name] <= complete:
                waiting.remove(name)
                tasks[executor.submit(build, name)] = name
        require(tasks, "import cycle")
        for f in pool.wait(tasks, return_when=pool.FIRST_COMPLETED).done:
            f.result()
            complete.add(tasks.pop(f))

audit = (reports / "Audit.log").read_text()
lines = [l for l in audit.splitlines() if "depends on axioms:" in l or "does not depend on any axioms" in l]
require(len(lines) == sources["Audit"].read_text().count("#print axioms"), "missing report")
for line in lines:
    if "depends on axioms:" in line:
        axioms = set(line.split("[")[-1].rstrip("]").split(", "))
        require(axioms <= {"propext", "Classical.choice", "Quot.sound"}, line)
(reports / "axioms.txt").write_text("\n".join(lines)+"\n")
print("Axiom reports", len(lines), flush=True)
require(all(hashes[str(p)] == digest(p) for p in files), "source changed during build")
(reports / "compiled.sha256").write_text(source_hash)
print("Starting fresh kernel replay", flush=True)
run(["leanchecker", "--fresh", "--verbose", "Results"], reports / "fresh.log")
print("Stock kernel replay passed", flush=True)
