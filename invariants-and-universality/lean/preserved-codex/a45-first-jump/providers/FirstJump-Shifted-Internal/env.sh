R="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "${A43:-$R/../a43}/env.sh"
export LEAN_PATH="$R/build:$RROOT/build"
export LEAN_NUM_THREADS=2
