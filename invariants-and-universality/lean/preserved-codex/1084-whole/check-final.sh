#!/usr/bin/env bash
# Compile only the new entry against the exact ordered providers.
set -euo pipefail
cd "$(dirname "$0")"
if [ -f SHA256SUMS ]; then sha256sum --quiet -c SHA256SUMS; fi
if [ -r {original-workspace-root}/IU1084-Bridge/env ] && [ -z "${IU1084_PROVIDER_PATH:-}" ]; then
  PATH="{original-workspace-root}/lean/bin:$PATH"
  IU1084_PROVIDER_PATH="{original-workspace-root}/IU1084-Bridge/result:{original-workspace-root}/IU1084-Bridge/lib:{original-workspace-root}/IU1084-Law/entryobj:{original-workspace-root}/IU1084/entryobj:{original-workspace-root}/IU1084/obj:$(cat {original-workspace-root}/lpath)"
fi
out=${IU1084_OUT:-$(mktemp -d "${TMPDIR:-/tmp}/IU1084Final.XXXXXXXX")}
mkdir -p "$out"
export LEAN_PATH="$out:${IU1084_PROVIDER_PATH:?set to the exact providers.tsv closure and pinned Mathlib paths}" LEAN_NUM_THREADS=2
flags=(--trust=0 -j2 -DwarningAsError=true -DautoImplicit=false)
logcheck () {
  file="$out/$1"
  shift
  r=0
  {
    echo "+ $*"
    lean --version
    sha256sum IU1084Final*.lean providers.tsv public-order.tsv check-final.sh
    "$@" || r=$?
    if [ -f "$out/IU1084Final.olean" ]; then sha256sum "$out/IU1084Final.olean"; fi
    echo "exit $r"
  } >"$file" 2>&1
  if [ "$r" -ne 0 ]; then head -60 "$file"; exit "$r"; fi
  tail -4 "$file"
}
echo "Logs and new object in $out"
logcheck entry.strict lean "${flags[@]}" -R . -o "$out/IU1084Final.olean" IU1084Final.lean
logcheck entry.kernel leanchecker -v IU1084Final
logcheck entry.named lean "${flags[@]}" --run IU1084FinalReplay.lean IU1084FinalAudit.lean
logcheck audit.strict lean "${flags[@]}" -R . IU1084FinalAudit.lean
