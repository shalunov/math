export LC_ALL=C
unset PYTHONOPTIMIZE
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
: "${RR:=${FIRSTJUMP_BOOK:-$ROOT/deps/book}/invariants-and-universality/lean/preserved-codex/a43-relative-randomness}"
: "${FIRSTJUMP_BOOK:=$(cd "$RR/../../../.." && pwd)}"
: "${FIRSTJUMP_PROVIDERS:=$RR/build}"
export RR FIRSTJUMP_BOOK FIRSTJUMP_PROVIDERS
export LEAN_PATH="$ROOT/build:$FIRSTJUMP_PROVIDERS"
