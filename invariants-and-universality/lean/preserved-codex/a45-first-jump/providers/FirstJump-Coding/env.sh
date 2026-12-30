export CROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export DROOT="${FIRSTJUMP_DEPS:-$CROOT/deps}"
export RROOT="${FIRSTJUMP_RR:-$DROOT/book/invariants-and-universality/lean/preserved-codex/a43-relative-randomness}"
export PATH="$DROOT/lean/bin:$PATH"
export LEAN_PATH="$CROOT/build:$RROOT/build:$DROOT/mathlib/.lake/build/lib/lean"
for p in "$DROOT"/mathlib/.lake/packages/*; do export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; done
export MATHLIB_CACHE_DIR="$DROOT/lcache"
