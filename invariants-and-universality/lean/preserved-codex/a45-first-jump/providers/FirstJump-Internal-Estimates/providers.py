"""Build and hash-check the pinned import closure in dependency order."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import os
import re
import subprocess


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def pairs(source):
    for row in Path(source).read_text().splitlines():
        checksum, name = row.split()
        yield name, checksum


def require(name):
    if not os.environ.get(name):
        raise SystemExit(f"Set {name} to its extracted source root")
    return Path(os.environ[name]).resolve()


public = require("PUBLIC")
out = Path(os.getenv("OUT", "build")).resolve()
os.environ["LEAN_PATH"] = f"{out}:{public / 'build'}"
os.environ["LEAN_NUM_THREADS"] = "2"
jobs = int(os.getenv("JOBS", "3"))
modules = {}
depends = {}
pub_hash = dict(pairs("public.sha256"))
up_hash = dict(pairs("upstream-objects.sha256"))


def register(tag, checksum, rel):
    root = require(tag)
    source = root / rel
    if digest(source) != checksum:
        raise ValueError(f"Source mismatch at {source}")
    is_public = tag == "PUBLIC"
    opt = ["-R", "stock"] if rel.startswith("stock/") else []
    mod = rel.removeprefix("stock/").removesuffix(".lean")
    obj = mod + ".olean"
    dest = (public / "build" if is_public else out) / obj
    expected = (pub_hash if is_public else up_hash)["build/" + obj]
    name = mod.replace("/", ".")
    if name in modules:
        raise ValueError(f"Duplicate module {name}")
    modules[name] = (root, rel, opt, dest, expected)
    depends[name] = set(re.findall(r"^import ([\w.]+)", source.read_text(), re.M))


for rel, checksum in pairs("public-sources.sha256"):
    register("PUBLIC", checksum, rel)
for row in Path("upstream.tsv").read_text().splitlines():
    register(*row.split("\t"))
assert len(modules) == len(pub_hash) + len(up_hash)


def build(name):
    root, rel, opt, dest, expected = modules[name]
    if not dest.is_file() or digest(dest) != expected:
        dest.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["lean", "-j2", "-DwarningAsError=true", *opt,
                        "-o", str(dest), rel], cwd=root, check=True)
        if digest(dest) != expected:
            raise ValueError(f"Object mismatch at {dest}")
        print("Rebuilt", name, flush=True)


known = set(modules)
todo = set(known)
done = set()
running = {}
with ThreadPoolExecutor(max_workers=jobs) as pool:
    while todo or running:
        ready = sorted(n for n in todo if depends[n] & known <= done)
        for n in ready[:jobs-len(running)]:
            running[pool.submit(build, n)] = n
            todo.remove(n)
        if not running:
            raise ValueError("Dependency cycle " + repr(todo))
        for item in wait(running, return_when=FIRST_COMPLETED).done:
            item.result()
            done.add(running.pop(item))
print(f"Verified {len(pub_hash)} public and {len(up_hash)} private sources and compiled objects")
