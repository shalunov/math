#!/usr/bin/env python3
"""Compile the polycyclic theorem against a pinned public checkout of shalunov/math.

A Python 3.9+ standard library and the upstream Lean toolchain suffice.
Optional replay invokes the six bundled checkers on the generated data.
Use only on local source and toolchain files that you trust.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
UPSTREAM = "Exhaustion TwoScale Polynomial Kernel Stabilizers Clusters".split()
PROOF = (
    "Window Horizontal Transfer LocalAlgebra LocalPacking LocalCuts LocalReadings "
    "LocalExtension Symbolic PolycyclicRules NilpotentByPolycyclic CyclicSeries"
).split()
TARGETS = ["Weiss.nilpotent_by_polycyclic", "Weiss.nilpotent_by_cyclic_series"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def pinned(root):
    for line in (HERE / "upstream.sha256").read_text().splitlines():
        digest, name = line.split(None, 1)
        require(hashlib.sha256((root / name).read_bytes()).hexdigest() == digest,
                f"Unexpected upstream bytes in {name}")
    print("Pinned upstream sources and Lake files match.", flush=True)


def command(cmd, cwd, env=None, output=None):
    return subprocess.run(cmd, cwd=cwd, env=env, check=True, stdout=output, text=True)


def check_export(data, targets):
    """Inspect the named declaration closure, independent of the log output."""
    names = {0: ""}
    axioms, theorems = set(), set()
    digest = hashlib.sha256()
    with data.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                part = row.get("str") or row["num"]
                label = str(part.get("str", part.get("i")))
                names[row["in"]] = (names[part["pre"]] + "." + label).lstrip(".")
            elif line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)["axiom"]["name"]])
            elif line.startswith(b'{"thm":'):
                theorems.add(names[json.loads(line)["thm"]["name"]])
    require(axioms == AXIOMS, f"Unexpected export axioms {axioms}")
    needed = set(targets) | {
        "Weiss.nil_kernel", "Weiss.nil_exterior", "Weiss.Window.Rule.follow",
        "Weiss.Window.transfer", "Weiss.Window.polycyclicRules",
        "Weiss.hyperfinite_of_domain_covers",
    }
    require(needed <= theorems, f"Missing from export {needed - theorems}")
    earlier = {
        "Weiss.nil_packing", "Weiss.Chart.clustering", "Weiss.Chart.solve",
        "Weiss.hyperfinite_nil_extension", "Weiss.hyperfinite_nil_by_fg_nil",
        "Weiss.nilpotent_extensions",
    }
    require(not (theorems & earlier), f"Unexpected dependencies {theorems & earlier}")
    print("Exported theorem dependency audit passed.")
    print("Export axioms", sorted(axioms))
    print("Export SHA-256", digest.hexdigest(), flush=True)


def replay(bindir, data, targets, env):
    config = data.with_suffix(".json")
    config.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(data),
        "permitted_axioms": sorted(AXIOMS), "unpermitted_axiom_hard_error": True,
        "num_threads": 4, "nat_extension": True, "string_extension": True,
    }))
    with data.open("wb") as handle:
        command([bindir / "leanexport", "CyclicSeries", "--", *targets],
                data.parent, env, handle)
    check_export(data, targets)
    for name, *args in [
        ("leanchecker", "--from-export", data),
        ("leanchecker-paranoid", "--from-export", data),
        ("lean4lean", "--import", data),
        ("nanoda_bin", config),
        ("con-leche", data),
        ("con-ron", data),
    ]:
        print("Replaying", name, flush=True)
        command([bindir / name, *args], data.parent, env)
        print(name, "accepted the export.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="Path to borel-hyperfiniteness")
    parser.add_argument("--replay", action="store_true", help="Also run all six bundled checkers")
    options = parser.parse_args()
    root = options.upstream.resolve()
    pinned(root)
    command(["lake", "build", "BorelProof.Clusters"], root)
    pinned(root)

    def lake_env(cmd):
        return command(["lake", "env", *cmd], root, output=subprocess.PIPE).stdout.strip()

    lib = lake_env(["printenv", "LEAN_PATH"])
    bindir = Path(lake_env(["lean", "--print-prefix"])) / "bin"
    with tempfile.TemporaryDirectory(prefix="weiss-check-") as tmp:
        build = Path(tmp).resolve()
        (build / "BorelProof").mkdir()
        env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep + lib, LEAN_ABORT_ON_PANIC="1")
        env["PATH"] = str(bindir) + os.pathsep + env["PATH"]
        lean = bindir / "lean"
        command([lean, "--version"], build, env)

        def compile_module(folder, rel, strict):
            print("Checking", rel, flush=True)
            args = [lean] + (["-DwarningAsError=true"] if strict else [])
            args += ["-o", build / (rel + ".olean"), rel + ".lean"]
            command(args, folder, env)

        # Re-elaborate each pinned BorelProof source into the new build path.
        # The proof imports neither Challenge nor Solution.
        for name in UPSTREAM:
            compile_module(root, "BorelProof/" + name, False)
        for name in PROOF:
            compile_module(HERE, name, True)
        targets = list(TARGETS)
        for name in ["Audit"]:
            report = command([lean, "-DwarningAsError=true", name + ".lean"], HERE, env,
                             output=subprocess.PIPE).stdout
            print(report, end="", flush=True)
            for line in (HERE / (name + ".lean")).read_text().splitlines():
                if line.startswith("#print axioms "):
                    theorem = line.split()[-1]
                    result = f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    require(result in report, f"Failed axiom audit for {theorem}")
        if options.replay:
            replay(bindir, build / "proof.ndjson", targets, env)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
