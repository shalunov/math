#!/usr/bin/env python3
"""Named proof export and direct replay. Adapted from the monograph's
weiss-A13/Lean/check.py. The only root is the combined theorem."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

TARGET = "G53.appendix_A_5_3_complete"
KERNEL = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    TARGET, "G53.appendix_A_5_3", "G53.appendix_A_5_3_on",
    "G53.scattered_singular_rays", "G53.scattered_layers", "G53.countable_paths",
    "G53.layers_on", "G53.countable_paths_on", "G53.scattered_on",
    "G53.restricted_criterion", "G53.finite_ray_criterion", "G53.path_section_bound",
    "G53.path_support", "G53.permit_eventual", "G53.permit_symm", "G53.permit_borel",
    "G53.path_exhaustion", "G53.path_exhaustion_on", "G53.path_capture",
    "G53.path_decode", "G53.endpoints_finite", "G53.Inactive.finite",
    "G53.singular_iff", "G53.free_not_scattered", "G53.active_children",
    "G53.active_move", "G53.active_borel", "G53.cosets", "G53.rigid_realize",
    "G53.rigid_down", "G53.rigid_conj", "G53.generated", "G53.Q_detect",
    "G53.scatter_cover", "G53.Scattered.no_bad_singleton", "G53.layers_select",
    "G53.layers_of_cover", "G53.cover_selection", "G53.countable_scattered",
    "Weiss.Hyperfinite.of_eventual", "Weiss.Hyperfinite.monotone_witness"
}

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def inspect(file):
    names = {0: ""}
    digest = hashlib.sha256()
    axioms, thms, defs = set(), set(), set()
    with file.open("rb") as stream:
        for i, line in enumerate(stream):
            digest.update(line)
            row = json.loads(line)
            if i == 0:
                require(row["meta"]["lean"]["githash"] == KERNEL, "incorrect Lean")
            if "in" in row:
                part = row.get("str") or row["num"]
                label = str(part.get("str", part.get("i")))
                names[row["in"]] = (names[part["pre"]] + "." + label).lstrip(".")
            elif "axiom" in row:
                axioms.add(names[row["axiom"]["name"]])
            elif "thm" in row:
                thms.add(names[row["thm"]["name"]])
            elif "def" in row:
                d = row["def"]
                require(d["safety"] == "safe", "non-safe definition in proof")
                defs.add(names[d["name"]])
    print("target", TARGET)
    print("SHA256", digest.hexdigest(), "bytes", file.stat().st_size)
    print("axioms", sorted(axioms))
    print("theorems", len(thms), "definitions", len(defs))
    require(axioms == AXIOMS, f"unexpected axioms {axioms}")
    require(not any(n.endswith("._unsafe_rec") for n in defs | thms),
            "compiler helper in proof")
    require(thms >= REQUIRED, f"missing reductions {sorted(REQUIRED - thms)}")
    print("named proof reductions", ", ".join(sorted(REQUIRED)))
    print("EXPORT_AUDIT_OK", flush=True)

def replay(work):
    work.mkdir(parents=True, exist_ok=False)
    file = work / "proof.ndjson"
    bindir = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    config = work / "nanoda.json"
    config.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(file),
        "permitted_axioms": sorted(AXIOMS), "unpermitted_axiom_hard_error": True,
        "num_threads": 2, "nat_extension": True, "string_extension": True
    }))
    env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_ABORT_ON_PANIC="1")
    print("leanexport G53Main --", TARGET, flush=True)
    with file.open("xb") as output:
        subprocess.run([bindir / "leanexport", "G53Main", "--", TARGET],
                       env=env, check=True, stdout=output)
    inspect(file)
    ref = hashlib.file_digest if hasattr(hashlib, "file_digest") else None
    expected = hashlib.sha256(file.read_bytes()).digest()
    for program, *args in [
        ("leanchecker", "--from-export", file),
        ("leanchecker-paranoid", "--from-export", file),
        ("lean4lean", "--import", file),
        ("nanoda_bin", config),
        ("con-leche", file),
        ("con-ron", file),
    ]:
        print("running", program, *[str(a.name if isinstance(a, Path) else a) for a in args], flush=True)
        subprocess.run([bindir / program, *args], check=True, env=env)
        with file.open("rb") as stream:
            actual = ref(stream, "sha256").digest() if ref else hashlib.sha256(stream.read()).digest()
        require(actual == expected, "export changed during replay")
        print("ACCEPTED", program, flush=True)
    print("SIX_REPLAYS_OK", flush=True)

if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--inspect":
        inspect(Path(sys.argv[2]))
    else:
        require(len(sys.argv) == 2, "pass a fresh export directory")
        replay(Path(sys.argv[1]).resolve())
