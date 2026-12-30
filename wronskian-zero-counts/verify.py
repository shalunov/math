"""Verify the local research note, without network access or repository writes.

    python3 -B verify.py
    python3 -B verify.py --full
    python3 -B verify.py --hashes-only
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MAIN = ROOT / "wronskian.tex"
COMPANION = ROOT / "puiseux.tex"
EXPECTED_PAGES = {MAIN.name: 100, COMPANION.name: 24}


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def check_files():
    expected = {}
    manifest = ROOT / "SHA256SUMS"
    for line in manifest.read_text(encoding="utf-8").splitlines():
        value, name = line.split("  ", 1)
        check(re.fullmatch(r"[0-9a-f]{64}", value), "invalid SHA-256")
        check(re.fullmatch(r"[a-zA-Z0-9_.-]+", name) and name not in expected,
              "invalid filename or duplicate in manifest")
        path = ROOT / name
        check(path.is_file() and digest(path) == value, f"file differs from manifest: {name}")
        expected[name] = value
    for name in ("README.md", "checks.md", "verify.py",
                 "certificate.py", "circle_certificate.py", "symbolic_checks.py",
                 "label_checks.py", "sector_checks.py",
                 "rational-centers.json", "corner-centers.json", "requirements.txt", MAIN.name, COMPANION.name,
                 "wronskian.pdf", "puiseux.pdf"):
        check(name in expected, f"missing manifest entry: {name}")
    print(f"PASS   {len(expected)} files match SHA256SUMS", flush=True)
    return set(expected)


def source_checks(names):
    modules = []
    nlabels = 0
    masters = (MAIN, COMPANION)
    for main in masters:
        master = main.read_text(encoding="utf-8")
        inputs = [stem + ".tex" for stem in re.findall(r"\\input\{([^}]+)\}", master)]
        modules.extend(inputs)
        source = "\n".join((ROOT / x).read_text(encoding="utf-8")
                           for x in [main.name] + inputs)
        labels = Counter(re.findall(r"\\label\{([^}]+)\}", source))
        refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", source))
        check(len(labels) > 0 and max(labels.values()) == 1, "missing or duplicate TeX labels")
        check(refs <= labels.keys(), f"undeclared TeX references: {refs - labels.keys()}")
        nlabels += len(labels)
    check(len(set(modules)) == len(modules) and
          set(modules) == {x for x in names if x.endswith(".tex")} - {m.name for m in masters},
          "the TeX masters and source manifest disagree")
    for name in sorted(n for n in names if n.endswith(".md")):
        body = (ROOT / name).read_text(encoding="utf-8")
        targets = re.findall(r"\[[^\]\n]+\]\(([^)\n]+)\)", body)
        for target in targets:
            if target.startswith(("https://", "#")):
                continue
            file = target.split("#", 1)[0]
            check(file in names | {"SHA256SUMS"}, f"unlisted local link in {name}: {file}")
        check(not re.search(r"^\$$", body, re.M), f"isolated math delimiter in {name}")
        check(len(re.findall(r"^\$\$$", body, re.M)) % 2 == 0, "unpaired display math")
    print(f"PASS   {len(modules)} TeX inputs, {nlabels} labels checked within their masters and local Markdown links",
          flush=True)


def build(main=MAIN, strict_layout=False):
    with tempfile.TemporaryDirectory(prefix="wronskian-") as temp:
        out = Path(temp)
        for _ in range(3):
            result = subprocess.run(
                ["pdflatex", "-no-shell-escape", "-file-line-error", "-halt-on-error",
                 "-interaction=nonstopmode", f"-output-directory={temp}", main.name],
                cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, errors="replace")
            check(result.returncode == 0, "TeX compilation failed\n" + result.stdout[-2500:])
        log = (out / main.with_suffix(".log").name).read_text(encoding="utf-8", errors="replace")
        issues = re.findall(r"^.*(?:[Oo]verfull \\[hv]box|undefined references|"
                            r"multiply defined|Rerun to get cross-references|"
                            r"Reference .* undefined|destination with the same identifier).*$",
                            log, re.M)
        check(not issues, "TeX diagnostics\n" + "\n".join(issues[:12]))
        pdf = out / main.with_suffix(".pdf").name
        # pdfTeX may wrap the summary even in the middle of a word or number.
        result = re.search(r"\((\d+) pages?,\s*(\d+) bytes\)", "".join(log.splitlines()))
        check(result is not None and pdf.stat().st_size == int(result.group(2)) > 10000,
              "missing or inconsistent TeX build summary")
        pages = int(result.group(1))
        expected = EXPECTED_PAGES[main.name]
        if pages != expected:
            message = f"{main.name}: rebuilt PDF has {pages} pages; released PDF has {expected}"
            check(not strict_layout, message)
            print(f"NOTE   {message}. TeX distributions can differ.", flush=True)
        print(f"PASS   three TeX passes, {pages} pages", flush=True)
        stored = ROOT / pdf.name
        if stored.exists():
            if digest(pdf) == digest(stored):
                print("PASS   rebuilt PDF is byte-identical to the saved PDF", flush=True)
            else:
                print("NOTE   compiled PDF differs in bytes. TeX distributions can differ.",
                      flush=True)


def circles(full):
    from circle_certificate import ordinary_count
    series = {
        1: {1: (0, 144), 2: (8, 692), 3: (44, 3324), 4: (236, 17452), 5: (1196, 77194)},
        2: {1: (12, 2160), Fraction(5, 4): (74, 6952), Fraction(3, 2): (384, 34800)},
        3: {Fraction(1, 4): (0, 5904), Fraction(1, 2): (936, 88900)},
    }
    fast = {1: 3, 2: 1, 3: Fraction(1, 4)}
    for height, table in series.items():
        for radius, expected in table.items():
            if not full and radius > fast[height]:
                continue
            observed = ordinary_count(radius, height)
            check(observed == expected, f"winding mismatch at h={height}, r={radius}")
            print(f"PASS   h={height}, r={radius}, {observed[0]} zeros, {observed[1]} arcs",
                  flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--hashes-only", action="store_true",
                         help="only compare the files and check source references")
    options.add_argument("--full", action="store_true", help="certify all tower and sector boundary counts")
    parser.add_argument("--strict-layout", action="store_true",
                        help="require the released PDF page counts when building")
    args = parser.parse_args()
    source_checks(check_files())
    if args.hashes_only:
        return
    build(strict_layout=args.strict_layout)
    build(COMPANION, strict_layout=args.strict_layout)
    for program in ("symbolic_checks.py", "label_checks.py", "certificate.py"):
        subprocess.run([sys.executable, "-B", program], check=True, cwd=ROOT)
    sectors = [sys.executable, "-B", "sector_checks.py"]
    subprocess.run(sectors + (["--full"] if args.full else []), check=True, cwd=ROOT)
    circles(args.full)
    print("PASS   all requested checks completed", flush=True)


if __name__ == "__main__":
    main()
