#!/usr/bin/env python3
"""Verify the manifest and compile its rows in order at Lean trust level zero.

  source audit/env.sh MATHLIB
  python3 audit/strict.py --checkout REPO [--fixed-checkout REPO2] WORK
  source audit/env.sh MATHLIB WORK

Use an empty or absent WORK directory. The default compiles every project
module from checked source. Only the original workspace can opt in to reuse
of prior public objects, verified against the §10.8.2 object receipt.
"""
import json
import os
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory
from pathlib import Path

sys.dont_write_bytecode = True
from inventory import (FIXED, MATHLIB, arguments, command, imports, inventory,
                       prefix, read_tsv, require, sha, write_tsv)

OBJECTS = "6774c14612990628720d674b937e1f5f77baa2b678f2d01e967a95729be4beed"
FLAGS = ["-j1", "-t0", "-DwarningAsError=true"]


def environment(args):
    pins = {"mathlib": MATHLIB}
    lake = json.loads((args.mathlib / "lake-manifest.json").read_text())
    pins.update({pkg["name"]: pkg["rev"] for pkg in lake["packages"]})
    tools = {}
    for tool in ("lean", "leanchecker", "leanexport"):
        path = prefix() / "bin" / tool
        if path.is_file():
            tools[tool] = sha(path.read_bytes())
    roots = []
    for pkg in args.packages:
        key = "mathlib" if pkg == args.mathlib else pkg.name
        rev = command("git", "-C", pkg, "rev-parse", "HEAD")
        require(pins.get(key) == rev, f"{key} revision {rev}")
        tools[key] = rev
        base = pkg / ".lake/build/lib/lean"
        if base.is_dir():
            roots.append(base)
    require(pins.keys() <= tools.keys(), f"missing packages {pins.keys() - tools.keys()}")
    return roots, [dict(component=k, commit_or_sha256=v) for k, v in tools.items()]


def copy_verified_public(args, rows, dest):
    receipt = args.receipts / "objects.tsv"
    require(sha(receipt.read_bytes()) == OBJECTS, receipt)
    providers = {r["module"]: "new" if r["git_revision"] == FIXED else "public"
                 for r in rows if r["kind"] == "public"}
    for item in read_tsv(receipt):
        m = item["module"]
        if m not in providers:
            continue
        part = item["part"]
        b = (args.workspace / "fixed-run" / providers[m] / part).read_bytes()
        require(sha(b) == item["sha256"], part)
        (dest / part).write_bytes(b)
    require({p.stem for p in dest.glob("*.olean")} == providers.keys(), "public object closure")
    print(f"Verified and staged {len(providers)} public modules from {receipt}", flush=True)


def verify_or_build(args, src, rows, work):
    packages, tools = environment(args)
    new, public = work / "new", work / "public"
    new.mkdir()
    public.mkdir()
    roots = [new, public, *packages]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)))
    lean = prefix() / "bin/lean"
    print(command(lean, "--version"), flush=True)
    if args.reuse_public:
        copy_verified_public(args, rows, public)
    objects, compiled, reused = [], 0, 0
    for row in rows:
        m = row["module"]
        f = src / (m + ".lean")
        base = public if row["kind"] == "public" else new
        obj = base / (m + ".olean")
        reuse = args.reuse_public and base == public
        if args.dry_run and not reuse:
            continue
        actual = imports(f, roots, False)
        require(actual == row["direct_imports"].split(), f"{m} object dependencies {actual}")
        print(row["order"], m, row["sha256"], flush=True)
        if reuse:
            reused += 1
        else:
            cmd = [str(lean), *FLAGS, "-o", str(obj), f.name]
            print(shlex.join(cmd), flush=True)
            subprocess.run(cmd, cwd=src, env=env, check=True)
            compiled += 1
        require(obj.is_file(), obj)
        for part in sorted(base.glob(m + ".*")):
            objects.append(dict(module=m, part=part.name, sha256=sha(part.read_bytes())))
    if args.dry_run:
        print(f"Dry run passed. {len(rows)} sources, {reused} verified providers. No compilation.")
        return
    write_tsv(work / "objects.tsv", ["module", "part", "sha256"], objects)
    write_tsv(work / "environment.tsv", ["component", "commit_or_sha256"], tools)
    print(f"SUCCESS {args.root}, {compiled} compiled, {reused} reused.", flush=True)


def main():
    args = arguments(strict=True)
    require(not args.reuse_public or args.workspace, "--reuse-public requires --workspace")
    require(args.dry_run or args.work, "supply WORK or --dry-run")
    with TemporaryDirectory() as tmp:
        stage = Path(tmp).resolve()
        src = stage / "src"
        src.mkdir()
        rows = inventory(args, src)
        work = stage / "work" if args.dry_run else args.work.resolve()
        work.mkdir(parents=True, exist_ok=True)
        require(not any(work.iterdir()), f"expected empty work directory {work}")
        verify_or_build(args, src, rows, work)


if __name__ == "__main__":
    main()
