export FJROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$FJROOT/upstream/env.sh"
export LEAN_PATH="$FJROOT/build:$LEAN_PATH"
export LEAN_NUM_THREADS=2
