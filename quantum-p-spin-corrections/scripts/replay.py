#!/usr/bin/env python3
"""Rebuild the exact closure, or replay with an explicitly supplied verified object ledger."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
ENTRY = "Pass6StrictThermalPressure"
FINAL_NAME = "Paper3.Pass6.strictThermalPressure"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BASE_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def hash_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cmd, log, environment=None):
    with log.open("w") as output:
        proc = subprocess.run(cmd, cwd=SRC, env=environment, stdout=output,
                              stderr=subprocess.STDOUT)
    if proc.returncode:
        print(log.read_text())
        raise SystemExit(proc.returncode)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="new directory for objects and logs")
    parser.add_argument("--verified-cache", type=Path, help=
                        "optional prior verified build with build/ and objects.tsv; never reused for the entry theorem")
    parser.add_argument("--full-kernel", action="store_true", help=
                        "also replay all transitive dependencies, including Mathlib, from an empty kernel")
    options = parser.parse_args()
    if options.output:
        work = options.output.resolve()
        work.mkdir()
    else:
        work = Path(tempfile.mkdtemp(prefix="paper3-proof-"))
    print(f"Replay directory: {work}", flush=True)
    out = work / "build"
    logs = work / "logs"
    out.mkdir()
    logs.mkdir()
    compiler = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.33.1," not in compiler or COMMIT not in compiler:
        raise SystemExit(f"Expected pinned Lean 4.33.1 ({COMMIT}), got {compiler}")
    print(compiler, flush=True)
    if not shutil.which("leanchecker"):
        raise SystemExit("leanchecker must come from the pinned Lean toolchain")
    checksums = {}
    for line in (SRC / "SHA256SUMS").read_text().splitlines():
        digest, rel = line.split("  ", 1)
        path = SRC / rel
        if hash_file(path) != digest:
            raise SystemExit(f"Source hash mismatch: {rel}")
        checksums[rel] = digest
    order = (ROOT / "modules.txt").read_text().splitlines()
    rels = [m.replace(".", "/") + ".lean" for m in order]
    if (len(set(rels)) != len(order) or not order or order[-1] != ENTRY or
        set(rels) != set(checksums) or set(rels) !=
            {p.relative_to(SRC).as_posix() for p in SRC.rglob("*.lean")}):
        raise SystemExit("Module order/source inventory disagree")
    dependency_path = os.environ.get("P3_MATHLIB_LEAN_PATH", "")
    dirs = []
    for entry in dependency_path.split(os.pathsep):
        if not entry:
            continue
        p = Path(entry).resolve()
        if p == ROOT or p == SRC or p == ROOT / "build" or p == ROOT / ".lake/build/lib/lean":
            continue
        if p.is_dir():
            dirs.append(p)
    if not dirs:
        raise SystemExit("No Mathlib object directories. Run lake exe cache get, or supply P3_MATHLIB_LEAN_PATH.")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [out, *dirs])
    external = (ROOT / "mathlib-imports.txt").read_text().splitlines()
    missing = [m for m in external if not any((p / (m.replace(".", "/") + ".olean")).is_file()
                                              for p in dirs)]
    if missing:
        raise SystemExit("Missing Mathlib build objects: " + ", ".join(missing)
                         + ". Fetch the matching cache or build the pinned Mathlib sources.")
    cache = options.verified_cache.resolve() if options.verified_cache else None
    old = {}
    if cache:
        for line in (cache / "objects.tsv").read_text().splitlines():
            name, source_sha, object_sha = line.split("\t")
            old[name] = source_sha, object_sha
    built = reused = 0
    changed = set()
    source_imports = re.compile(r"^(?:(?:public|private) )?import ([^\n]+)", re.M)
    ledger = []
    for name, rel in zip(order, rels):
        sub = name.replace(".", "/")
        obj = (out / sub).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        dep = {token for line in source_imports.findall((SRC / rel).read_text())
               for token in line.split("--", 1)[0].split()}
        cached = (cache / "build" / sub).with_suffix(".olean") if cache else None
        old_hashes = old.get(name)
        if (name != ENTRY and cached and old_hashes and old_hashes[0] == checksums[rel]
            and not (dep & changed) and cached.is_file() and hash_file(cached) == old_hashes[1]):
            obj.write_bytes(cached.read_bytes())
            reused += 1
        else:
            log = logs / f"{name}.log"
            run(["lean", "-j1", "-o", str(obj), rel], log, env)
            text = log.read_text()
            if re.search(r"sorryAx|declaration uses .sorry.", text):
                raise SystemExit(f"Unaccepted declaration in {rel}")
            changed.add(name)
            built += 1
            print(f"compiled {name}", flush=True)
        ledger.append((name, checksums[rel], hash_file(obj)))
    (work / "objects.tsv").write_text("".join("\t".join(row) + "\n" for row in ledger))
    root_log = (logs / f"{ENTRY}.log").read_text()
    axiom_report = re.search(
        r"'" + re.escape(FINAL_NAME) + r"' depends on axioms: \[([^\]]*)\]", root_log)
    if not axiom_report or {x.strip() for x in axiom_report[1].split(",")} != BASE_AXIOMS:
        raise SystemExit(f"Unexpected axiom report:\n{root_log}")
    print(root_log, end="", flush=True)
    checker = ["leanchecker", "-v"]
    if options.full_kernel:
        checker += ["--fresh"]
    kernel_log = logs / f"{ENTRY}.kernel.log"
    run(checker + [ENTRY], kernel_log, env)
    print(kernel_log.read_text(), end="", flush=True)
    print(f"Success: {built} source modules compiled, {reused} compared objects reused; "
          "exact original theorem independently kernel-replayed.", flush=True)


if __name__ == "__main__":
    main()
