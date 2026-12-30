ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DEPS="${FJM_DEPS:-$ROOT/../deps}"
export PATH="$DEPS/lean-4.35.0-linux/bin:$PATH"
export LEAN_PATH="$ROOT/build:$DEPS/mathlib/.lake/build/lib/lean"
for p in "$DEPS"/mathlib/.lake/packages/*; do export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; done
BROOT="$ROOT/vendor/Brouwer"
