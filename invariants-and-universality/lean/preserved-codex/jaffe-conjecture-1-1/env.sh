export JROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export BOOK="${BOOK:-/workspace/monograph/invariants-and-universality}"
export DROOT="${DROOT:-$BOOK/lean/preserved-codex/deps}"
export ML="${ML:-$DROOT/mathlib}"
export RR="${RR:-$BOOK/lean/preserved-codex/a43-relative-randomness}"
export PATH="$DROOT/lean/bin:$PATH"
export DONOR_DIR="${DONOR_DIR:-$JROOT/build}"
export LEAN_PATH="$JROOT/build:$RR/build:$ML/.lake/build/lib/lean"
if [[ "$JROOT/build" != "$DONOR_DIR" ]]; then export LEAN_PATH="$JROOT/build:$DONOR_DIR:$RR/build:$ML/.lake/build/lib/lean"; fi
for p in "$ML"/.lake/packages/*; do export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; done
export LEAN_NUM_THREADS=2
