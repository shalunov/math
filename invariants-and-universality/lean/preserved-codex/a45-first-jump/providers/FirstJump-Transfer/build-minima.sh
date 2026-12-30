#!/usr/bin/env bash
# Build the exact ten Minima provider modules into the consumer's object root.
set -euo pipefail
cd "$(dirname "$0")"
out="${OUT:-recheck}"
root="$PWD/$out"
: "${MINIMA:?Set MINIMA to the extracted FirstJump-Minima directory}"
MINIMA="$(cd "$MINIMA" && pwd)"
if [[ -n "${A43:-}" ]]; then
  A43="$(cd "$A43" && pwd)"
  source "$A43/env.sh"
  (cd "$A43"; sha256sum --quiet -c "$MINIMA/ProviderObjects.sha256")
fi
export LEAN_PATH="$root/oleans:$LEAN_PATH"
export LEAN_NUM_THREADS=2
mkdir -p "$root/oleans/FirstJump/Minima"
cd "$MINIMA"
echo '2bbda0dfba6c7da96d33cc940c5e04fd14e35430429e703397568600d234f892  SHA256SUMS' | sha256sum --quiet -c -
sha256sum --quiet -c SHA256SUMS
build_minima_module() {
  lean -j2 -DwarningAsError=true -o "$root/oleans/$1.olean" "$1.lean"
  echo "OK $1"
}
build_minima_module FirstJump/Minima/Basic
(
  build_minima_module FirstJump/Minima/Sections
  build_minima_module FirstJump/Minima/Pair
  build_minima_module FirstJump/Minima/UniversalJoint
) &
pair_pid=$!
for mod in Compact LeftCE Jump Positive; do
  build_minima_module "FirstJump/Minima/$mod"
done
wait "$pair_pid"
build_minima_module FirstJump/Minima/Chain
build_minima_module FirstJump/Minima
sed -n 's|  build/FirstJump/|  FirstJump/|p' evidence/Objects.sha256 > "$root/Minima.sha256"
test "$(wc -l < "$root/Minima.sha256")" = 10
(cd "$root/oleans"; sha256sum --quiet -c "$root/Minima.sha256")
