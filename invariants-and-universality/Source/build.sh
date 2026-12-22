#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
name=Invariants-and-Universality
for pass in 1 2 3; do
  if ! pdflatex -file-line-error -halt-on-error -interaction=nonstopmode "$name.tex" >"$name.run"; then tail -35 "$name.run"; exit 1; fi
  grep '^Output written' "$name.log" || true
done
grep -E 'Warning|Overfull|^!' "$name.log" || true
