#!/usr/bin/env python3
"""Generate stable theorem links from the final LaTeX AUX and exact PDF.
Requires Poppler's pdfinfo and pdftotext; no TeX build is performed here.
"""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

KEY = re.compile(r"[A-Za-z0-9_.:/-]+")
NUMBER = re.compile(r"(?:[0-9]+|[A-Z])(?:\.[A-Z0-9]+)+")
WEISS = "weisstheorem.weiss.3"

def group(s, i):
    if i >= len(s) or s[i] != "{":
        raise ValueError("Expected balanced TeX group")
    start = i + 1
    depth = 1
    i = start
    while i < len(s):
        char = s[i]
        if char == "\\":
            i += 2
            continue
        if char == "{":
            depth += 1
        if char == "}":
            depth -= 1
            if depth == 0:
                return s[start:i], i + 1
        i += 1
    raise ValueError("Unclosed TeX group")

def fields(s, count):
    out = []
    i = 0
    for _ in range(count):
        while i < len(s) and s[i].isspace():
            i += 1
        x, i = group(s, i)
        out.append(x)
    if s[i:].strip():
        raise ValueError("Unexpected AUX label fields")
    return out

def numbered_dest(name):
    if name == WEISS:
        return "A.1.3"
    if name.startswith("theorem."):
        return name[len("theorem."):].replace(".app.", ".")
    return None

def pdf_data(pdf):
    source = pdf.read_bytes()
    sha = hashlib.sha256(source).hexdigest()
    blob = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
    if not source.startswith(b"%PDF-"):
        raise ValueError("Not a PDF")
    dest = {}
    page_labels = {}
    raw = subprocess.check_output(["pdfinfo", "-dests", str(pdf)], text=True)
    for line in raw.splitlines()[1:]:
        m = re.fullmatch(r'\s*(\d+)\s+\[.*\]\s+"(.*)"', line)
        if not m:
            raise ValueError("Unexpected pdfinfo destination: " + line)
        page, name = int(m[1]), m[2]
        if name in dest:
            raise ValueError("Duplicate PDF destination: " + name)
        dest[name] = page
        if name.startswith("page."):
            if page in page_labels:
                raise ValueError("Duplicate printed-page destination")
            page_labels[page] = name[5:]
    # Confirm every destination actually lands on the matching visible heading;
    # do not trust AUX page fields, which can lag page breaks.
    text = subprocess.check_output(["pdftotext", "-layout", str(pdf), "-"], text=True)
    pages = text.split("\f")
    if pages[-1] == "":
        pages.pop()
    if set(page_labels) != set(range(1, len(pages) + 1)):
        raise ValueError("PDF printed-page destinations incomplete")
    results = {}
    for name, page in dest.items():
        number = numbered_dest(name)
        if number is None:
            continue
        if not NUMBER.fullmatch(number) or number in results:
            raise ValueError("Invalid or duplicate numbered destination: " + name)
        heading = r"\b(?:Theorem|Lemma|Corollary|Proposition|Remark|Example)\s+" + re.escape(number) + r"\b(?!\.\d)"
        if not re.search(heading, pages[page - 1]):
            raise ValueError(f"Destination {name} does not land on its heading, physical page {page}")
        results[number] = {"destination": name, "physical_page": page,
                           "printed_page": page_labels[page]}
    return {"sha256": sha, "git_blob": blob, "bytes": len(source), "pages": len(pages)}, results, dest, page_labels

def generate(aux, pdf, output, allow_removed):
    info, results, dest, page_labels = pdf_data(pdf)
    text = aux.read_text()
    aliases = {}
    locations = {}
    all_labels = set()
    for m in re.finditer(r"^\\newlabel\{([^}]+)\}", text, re.M):
        label = m[1]
        if label in all_labels:
            raise ValueError("Duplicate AUX label: " + label)
        all_labels.add(label)
        value, _ = group(text, m.end())
        number, printed, _, name, _ = fields(value, 5)
        if not KEY.fullmatch(label) or name not in dest or "page." + printed not in dest:
            raise ValueError("Missing or invalid semantic location: " + label)
        normalized = numbered_dest(name)
        if normalized is None:
            # A few unnumbered labels inherit an earlier anchor. The AUX page
            # is the actual location, so use its verified page destination
            # rather than pointing the reader to the inherited wrong page.
            physical = dest["page." + printed]
            precision = "anchor" if dest[name] == physical else "page"
            actual = name if precision == "anchor" else "page." + printed
            kind = ("section" if re.match(r"^(?:chapter|section|subsection|subsubsection)\.", name)
                    else "equation" if name.startswith("equation.") and precision == "anchor"
                    else "location")
            locations[label] = {"destination": actual, "physical_page": physical,
                                "printed_page": page_labels[physical], "kind": kind,
                                "precision": precision}
            continue
        if not KEY.fullmatch(label) or normalized != number:
            raise ValueError("Invalid semantic theorem label: " + label)
        if results.get(number, {}).get("destination") != name:
            raise ValueError("Missing or mismatched theorem destination: " + label)
        aliases[label] = number
    if output.exists():
        old = json.loads(output.read_text())
        removed = (set(old["aliases"]) | set(old.get("locations", {}))) - (set(aliases) | set(locations))
        if removed and not allow_removed:
            raise ValueError("Removed stable theorem labels (use --allow-removed only for intentional removal): " +
                             ", ".join(sorted(removed)))
    data = {"schema": 1, "pdf": info, "aliases": aliases, "locations": locations, "results": results}
    output.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    print(f"Generated {len(aliases)} theorem aliases + {len(locations)} other locations, {len(results)} numbered headings; PDF {info['sha256']}")

def verify(pdf, output):
    info, results, dest, page_labels = pdf_data(pdf)
    data = json.loads(output.read_text())
    if data["schema"] != 1 or data["pdf"] != info or data["results"] != results:
        raise ValueError("The theorem map does not describe the current exact PDF. Regenerate from final AUX.")
    if not data["aliases"] or any(not KEY.fullmatch(k) or v not in results for k,v in data["aliases"].items()):
        raise ValueError("Invalid semantic alias")
    locations = data["locations"]
    if set(locations) & set(data["aliases"]):
        raise ValueError("Duplicate semantic link key")
    for label, item in locations.items():
        page = item["physical_page"]
        if (not KEY.fullmatch(label) or dest.get(item["destination"]) != page
                or page_labels.get(page) != item["printed_page"]
                or item["kind"] not in {"section", "equation", "location"}
                or item["precision"] not in {"anchor", "page"}
                or (item["precision"] == "page" and item["destination"] != "page." + item["printed_page"])):
            raise ValueError("Invalid semantic location: " + label)
    print(f"Verified {len(data['aliases'])} theorem aliases + {len(locations)} other locations, {len(results)} numbered headings, {info['pages']} pages")

def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    g = sub.add_parser("generate")
    g.add_argument("aux", type=Path); g.add_argument("pdf", type=Path); g.add_argument("output", type=Path)
    g.add_argument("--allow-removed", action="store_true")
    v = sub.add_parser("verify")
    v.add_argument("pdf", type=Path); v.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.command == "generate":
        generate(args.aux, args.pdf, args.output, args.allow_removed)
    else:
        verify(args.pdf, args.output)

if __name__ == "__main__":
    main()
