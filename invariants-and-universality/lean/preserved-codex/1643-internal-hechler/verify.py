#!/usr/bin/env python3
"""Verify the frozen inputs, compile the new sources, then replay the named modules."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait

EXTRA = "20c85d4946d403a572a096174cfb6f3b859b6839"
ROOT = Path(__file__).resolve().parent
PIN = "c8d7e682408dd48e43a24a49ef3981f61e7d7392"
PRINT = "6fcbf322f7427c66d562949b1380a8b2cf5c36c9"
TEX = "invariants-and-universality/Source/Boundary-of-Universality.tex"
LEAN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
FLAGS = ["--trust=0", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DwarningAsError=true"]


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def get(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def module_path(name):
    return Path(*name.split("."))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="shalunov/math checkout at the public Lean pin")
    parser.add_argument("out", type=Path, help="new directory for objects and receipts")
    parser.add_argument("prev", type=Path, help="unpacked immutable Delta1643 directory")
    parser.add_argument("build", type=Path, help="previous build with objects and receipts")
    parser.add_argument("--resume", action="store_true", help="retain successful receipts with matching source and object hashes")
    args = parser.parse_args()
    repo = args.repo.resolve()
    base = repo / "invariants-and-universality/lean"
    out = args.out.resolve()
    receipts = out / "receipts"
    objects = out / "objects"
    out.mkdir(parents=True, exist_ok=args.resume)
    receipts.mkdir(exist_ok=args.resume)
    objects.mkdir(exist_ok=args.resume)
    pins = []
    require(get("git", "rev-parse", "HEAD", cwd=repo) == PIN, "Wrong repository commit")
    pins.append(f"public commit {PIN}")
    require(get("lean", "--githash", cwd=base) == LEAN, "Wrong Lean build")
    pins.append(get("lean", "--version", cwd=base))
    for cmd in ("lean", "leanchecker"):
        binary = Path(get("lean", "--print-prefix", cwd=base)) / "bin" / cmd
        pins.append(f"{cmd} SHA256 {sha(binary)}")
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        require(sha(base / name) == sha(ROOT / "inputs" / name), "Wrong " + name)
        pins.append(f"{name} SHA256 {sha(base / name)}")
    for pkg in json.loads((base / "lake-manifest.json").read_text())["packages"]:
        package = base / ".lake/packages" / pkg["name"]
        rev = get("git", "rev-parse", "HEAD", cwd=package)
        require(rev == pkg["rev"], f"Wrong version of {pkg['name']}")
        if pkg["name"] == "mathlib":
            require(rev == MATHLIB, "Wrong Mathlib commit")
        pins.append(pkg["name"]+" "+rev)
    tex = subprocess.check_output(["git", "show", PRINT+":"+TEX], cwd=repo)
    require(tex == (repo / TEX).read_bytes(), "Print and checkout TeX differ")
    excerpt = b"".join(tex.splitlines(keepends=True)[3660:3695])
    require(excerpt == (ROOT / "inputs/uni-answers.tex").read_bytes(), "Source excerpt mismatch")
    pins += [f"print commit {PRINT}", "print path "+TEX,
             "print blob "+get("git", "rev-parse", PRINT+":"+TEX, cwd=repo),
             "print SHA256 "+hashlib.sha256(tex).hexdigest(),
             "lines 3661-3695 SHA256 "+hashlib.sha256(excerpt).hexdigest()]
    with (ROOT / "inputs/public.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    tree = get("git", "ls-tree", "-r", PIN, "invariants-and-universality/lean", cwd=repo)
    blobs = {line.split("\t",1)[1]: line.split("\t",1)[0].split()[2] for line in tree.splitlines()}
    for row in rows:
        source = base / row["path"]
        require(sha(source) == row["sha256"] and
                blobs[str(source.relative_to(repo))] == row["git_blob"], f"Mismatch in {source}")
    pins.append(f"verified {len(rows)} public source blobs")
    supplement = list(csv.DictReader((ROOT/"inputs/supplement.tsv").open(),delimiter="\t"))
    for row in supplement:
        spec = EXTRA + ":invariants-and-universality/lean/" + row["path"]
        row["extra"] = subprocess.check_output(["git","show",spec],cwd=repo)
        require(hashlib.sha256(row["extra"]).hexdigest() == row["sha256"] and
                get("git","rev-parse",spec,cwd=repo) == row["git_blob"],"Supplement mismatch "+spec)
    pins.append(f"verified {len(supplement)} supplement blobs from {EXTRA}")
    rows.extend(supplement)
    pins.append("verify.py SHA256 "+sha(ROOT / "verify.py"))
    (receipts / "pins.txt").write_text("\n".join(pins)+"\n")
    prev, build = args.prev.resolve(), args.build.resolve()
    require(sha(prev/"SHA256SUMS") == "ccc43d23a95515b500822e5fb280dc06c345479cb1dcfbfdf1dd1da1179b26dd", "Prior manifest changed")
    get("sha256sum","--quiet","-c","SHA256SUMS",cwd=prev)
    path = (build/"receipts/paths.txt").read_text().split("LEAN_PATH=")[1].splitlines()[0]
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(objects)+":"+path)
    frozen = list(csv.DictReader((prev/"inputs/closure.tsv").open(),delimiter="\t"))
    require(len(frozen)==5066, "Prior inventory differs")
    for row in frozen:
        rel = module_path(row["module"]).with_suffix(".olean")
        obj = next((Path(p)/rel for p in path.split(":") if (Path(p)/rel).is_file()),None)
        require(obj and sha(obj)==row["olean_sha256"],"Missing or altered import "+str(rel))
    pins.append(f"verified prior manifest and {len(frozen)} prior olean hashes")
    (receipts / "pins.txt").write_text("\n".join(pins)+"\n")
    order = (ROOT / "inputs/order.txt").read_text().split()
    records = ["module\tsource_sha256\tolean_sha256\tstrict_exit\tkernel_exit"]
    (receipts / "paths.txt").write_text(
        "cwd="+str(ROOT / "src")+"\nLEAN_PATH="+env["LEAN_PATH"]+"\nLEAN_NUM_THREADS=1\n")

    def run(m, phase, cmd):
        prefix = receipts / (m+"."+phase)
        with (receipts / "commands.txt").open("a") as file:
            file.write(shlex.join(list(map(str, cmd)))+"\n")
        proc = subprocess.run(cmd, cwd=ROOT / "src", env=env, capture_output=True)
        Path(str(prefix)+".stdout").write_bytes(proc.stdout)
        Path(str(prefix)+".stderr").write_bytes(proc.stderr)
        require(proc.returncode == 0 and not proc.stderr,
                f"{phase} failed for {m}, see {prefix}.*")
        return proc.stdout.decode()

    previous = {}
    log = receipts / "checks.tsv"
    if args.resume and log.exists():
        previous = {line.split("\t")[0]: line for line in log.read_text().splitlines()[1:]}
    for m in order:
        src = ROOT / "src" / (m+".lean")
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", src.read_text()),
                f"Unexpected proof construct in {m}")
        obj = objects / (m+".olean")
        if m in previous:
            require(previous[m] == f"{m}\t{sha(src)}\t{sha(obj)}\t0\t0", "Stale check for "+m)
            records.append(previous[m])
            continue
        run(m, "strict", ["lean", *FLAGS, "-o", obj, src.name])
        replay = run(m, "kernel", ["leanchecker", "--verbose", m])
        require(("replaying "+m) in replay.splitlines(), f"No named replay for {m}")
        records.append(f"{m}\t{sha(src)}\t{sha(obj)}\t0\t0")
        log.write_text("\n".join(records)+"\n")
        print(f"{m} strict 0, kernel 0", flush=True)
    (receipts / "checks.tsv").write_text("\n".join(records)+"\n")
    if "IU1643DAudit" not in order:
        return
    audit = (receipts / "IU1643DAudit.strict.stdout").read_text()
    expected = re.findall(r"^#print axioms (.*)$", (ROOT / "src/IU1643DAudit.lean").read_text(), re.M)
    reports = re.findall(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", audit)
    require([n for n, _ in reports] == expected, "Missing or unexpected axiom report")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    lines = ["name\taxioms"]
    for name, axioms in reports:
        names = [a.strip() for a in axioms.split(",") if a.strip()]
        require(set(names) <= allowed, "Unexpected axiom for "+name)
        lines.append(name+"\t"+", ".join(names))
    (receipts / "axioms.tsv").write_text("\n".join(lines)+"\n")
    print(f"Accepted {len(reports)} named axiom reports.")

    query=(ROOT/"inputs/inventory.lean.txt").read_bytes()
    inventory=subprocess.run(["lean",*FLAGS,"--stdin"],input=query,capture_output=True,cwd=ROOT/"src",env=env,check=True)
    names=inventory.stdout.decode().splitlines()
    require(not inventory.stderr and len(set(names))==len(names),"Bad inventory")
    (receipts/"loaded.txt").write_bytes(inventory.stdout)
    prior={r['module']:r for r in frozen}
    require(set(names)==(set(prior)-{"IU1643Audit"})|set(order),"Unexpected transitive imports")
    closure=receipts/"closure.tsv"
    with closure.open("w") as f:
        writer=csv.DictWriter(f,fieldnames=frozen[0].keys(),delimiter="\t",lineterminator="\n")
        writer.writeheader()
        for name in names:
            if name in prior:
                row=prior[name]
                if row["origin"]=="delta":
                    row.update(origin="Delta1643",revision=sha(prev/"SHA256SUMS"))
            else:
                src=ROOT/"src"/(name+".lean")
                row=dict(module=name,origin="Join1643",revision="this-packet",
                         source_path=str(src.relative_to(ROOT)),source_sha256=sha(src),
                         olean_sha256=sha(objects/(name+".olean")))
            writer.writerow(row)
    print(len(names),"modules loaded")


if __name__ == "__main__":
    main()
