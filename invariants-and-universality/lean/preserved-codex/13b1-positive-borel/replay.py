"""Replay §13.B.1 with Lean 4.35.0 and the pinned stock Mathlib environment.

Run python3 replay.py NEW_DIRECTORY from this release. With --stage-only, verify
and stage the complete input but do not start the compiler. Never load older
project objects. Keep the output directory for the per-module logs.
"""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
ROOT = "IU13BMountPolicyCodePositiveBorel"
THEOREM = "IU13B1.positive_borel"
FLAGS = ["-t0", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DwarningAsError=true"]


def require(test, msg):
    if not test:
        raise RuntimeError(msg)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def git_blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()


def stage(out):
    for line in (HERE / "SHA256SUMS").read_text().splitlines():
        expected, name = line.split("  ", 1)
        require(sha((HERE / name).read_bytes()) == expected, f"release file changed: {name}")
    lake = json.loads((HERE.parents[1] / "lake-manifest.json").read_text())
    require(any(pkg["name"] == "mathlib" and pkg["rev"] == "56a005855ea17e0b0958f73ec801ae140b0a1679"
                for pkg in lake["packages"]), "unexpected Mathlib pin in monograph")
    files = sorted(HERE.glob("ORDERED-SOURCES-*.tsv"))
    stock = set((HERE / "kernel/bases").read_text().splitlines())
    require(len(stock) == 8 and all(x.startswith("Mathlib.") for x in stock), "stock boundary")
    records = {}
    for path in files:
        with path.open(encoding="utf-8") as handle:
            for row in csv.DictReader(handle, delimiter="\t"):
                mod = row["module"]
                require(mod.isidentifier() and mod not in records, mod)
                require(int(row["order"]) == len(records) + 1, f"out of order: {mod}")
                local = row["origin"] == "here"
                require(local or row["origin"] == "public", mod)
                source = (HERE if local else REPO) / row["path"]
                require(source.name == mod + ".lean" and not source.is_symlink(), str(source))
                b = source.read_bytes()
                require(sha(b) == row["source_sha256"] and git_blob(b) == row["git_blob"], str(source))
                imports = re.findall(r"^import ([A-Za-z0-9_.]+)", b.decode(), re.M)
                require(",".join(imports) == row["imports"], f"imports: {mod}")
                require(all(x in records or x in stock for x in imports), f"unknown import: {mod}")
                (out / "src" / source.name).write_bytes(b)
                records[mod] = row
    require(len(records) == 6298, "incomplete source manifest")
    used = {x for r in records.values() for x in r["imports"].split(",")}
    require(set(records) - used == {ROOT} and stock <= used, "unexpected root")
    require(sum(r["origin"] == "here" for r in records.values()) == 2206, "release inventory")
    print("PASS 6298 authenticated original sources and exact imports", flush=True)
    for f in ("Audit.lean", "WholeKernel.lean", "bases", "terminals"):
        shutil.copyfile(HERE / "kernel" / f, out / "kernel" / f)
    return records


def build(out, records, jobs):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require("4.35.0" in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version, version)
    env = os.environ.copy()
    paths = env.get("IU_MATHLIB_LEAN_PATH") or env.get("LEAN_PATH")
    require(paths, "supply the pinned stock Mathlib paths in IU_MATHLIB_LEAN_PATH")
    stock = [Path(d).resolve() for d in paths.split(os.pathsep) if d]
    for d in stock:
        require(not any(p.stem in records for p in d.glob("*.olean")), f"project objects in {d}")
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = os.pathsep.join([str(out / "obj")] + list(map(str, stock)))
    env["LEAN_SRC_PATH"] = str(out / "src")

    def compile_one(mod):
        src = f"src/{mod}.lean"
        obj = f"obj/{mod}.olean"
        cmd = ["lean", *FLAGS, "-R", "src", "-o", obj, src]
        with (out / "build" / (mod + ".strict")).open("x") as log:
            print(version, " ".join(cmd), sep="\n", file=log, flush=True)
            subprocess.run(cmd, cwd=out, env=env, check=True, stdout=log, stderr=subprocess.STDOUT)
            source = sha((out / src).read_bytes())
            require(source == records[mod]["source_sha256"], mod)
            print("source", source, file=log)
            print("object", sha((out / obj).read_bytes()), file=log)
            print("PASS", mod, file=log)

    # A job starts only after its direct monograph imports have all passed.
    deps = {n: {d for d in r["imports"].split(",") if d in records} for n, r in records.items()}
    children = {n: [] for n in deps}
    ready = []
    for n, parents in deps.items():
        if not parents:
            ready.append(n)
        for p in parents:
            children[p].append(n)
    running = {}
    total = 0
    with ThreadPoolExecutor(jobs) as pool:
        while ready or running:
            while ready and len(running) < jobs:
                n = ready.pop()
                running[pool.submit(compile_one, n)] = n
            for fut in wait(running, return_when=FIRST_COMPLETED).done:
                fut.result()
                n = running.pop(fut)
                total += 1
                print("PASS", total, n, flush=True)
                for child in children[n]:
                    deps[child].remove(n)
                    if not deps[child]:
                        ready.append(child)
    require(total == len(records), "incomplete compiler pass")

    def check(cmd, directory, name):
        with (out / name).open("x") as log:
            subprocess.run(cmd, cwd=directory, env=env, check=True, stdout=log, stderr=subprocess.STDOUT)
        return (out / name).read_text().splitlines()

    named = check(["leanchecker", "-v", ROOT], out, "named.log")
    require("replaying " + ROOT in named, "missing named check")
    types = check(["lean", *FLAGS, "kernel/Audit.lean"], out, "types.log")
    require(f"'{THEOREM}' depends on axioms: [propext, Classical.choice, Quot.sound]" in types,
            "unexpected axioms")
    result = check(["lean", *FLAGS, "--run", "WholeKernel.lean"], out / "kernel", "fresh.log")
    require("PASS " + THEOREM in result, "missing kernel result")
    reached = (out / "kernel/root-declarations.tsv").read_text().splitlines()
    require(len(reached) == 18820 and len({s.split("\t")[0] for s in reached}) == 4464,
            "unexpected proof dependency closure")
    print("PASS clean source, named kernel, exact types, axioms and fresh kernel")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="a new output directory")
    parser.add_argument("--stage-only", action="store_true")
    parser.add_argument("--jobs", type=int, default=1, help="concurrent Lean processes")
    args = parser.parse_args()
    require(args.jobs > 0, "positive job count required")
    out = args.out.resolve()
    out.mkdir(exist_ok=False)
    for name in ("build", "src", "obj", "kernel"):
        (out / name).mkdir()
    records = stage(out)
    if not args.stage_only:
        build(out, records, args.jobs)
