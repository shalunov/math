#!/usr/bin/env bash
# Start beside the four private handoff files in ../incoming. Fetch public pins
# only when they are unavailable. All build products remain local.
set -euo pipefail
cd "$(dirname "$0")"
parent="$(cd .. && pwd)"
pin=770747973d3b438194ff8a0ca5c55c2ee43d281f
part=invariants-and-universality/lean/preserved-codex/a43-relative-randomness
if ! test -e "$parent/a43/env.sh"; then
  repo="$parent/deps/math"
  mkdir -p "$repo" "$parent/a43"
  git -C "$repo" init -q
  git -C "$repo" cat-file -e "$pin^{commit}" 2>/dev/null ||
    git -C "$repo" fetch -q --depth 1 https://github.com/shalunov/math.git "$pin"
  git -C "$repo" archive "$pin:$part" | tar -C "$parent/a43" -xf -
fi
if ! test -x "$parent/deps/lean/bin/lean"; then
  bash "$parent/a43/bootstrap-deps.sh"
fi
source env.sh
(
  cd "$parent/incoming"
  echo '2a39b03e80383e8300c1bd186d99ecdfc0a96894c2e27e3c350477ff469f22e1  FirstJump-Majorants.tar.gz
9cd5b052e84ef5b41297faaff6e0a003f7674320342c154226408c6580e3dd5b  FirstJump-Transfer-private-77e9b35.tar.gz
e97eb45199765109a780b47f1150e80d7f784eb3031a197e83abe77e9ed482f1  FirstJump-Minima-private-88c2454.tar.gz
e3877cb1a4ec2202be0f927b763f0fd7a4c93c0198549a34923c6a1bfff7b6ef  FirstJump-Coding-private-ae041b1.tar.gz' | sha256sum --quiet -c -
  if ! test -f transfer/SHA256SUMS; then
    mkdir -p transfer
    tar --strip-components=1 -C transfer -xf FirstJump-Transfer-private-77e9b35.tar.gz
  fi
  if ! test -f minima/SHA256SUMS; then
    mkdir -p minima
    tar --strip-components=1 -C minima -xf FirstJump-Minima-private-88c2454.tar.gz
  fi
  if ! test -f "$MAJ/SHA256SUMS"; then
    mkdir -p "$MAJ"
    tar --strip-components=1 -C "$MAJ" -xf FirstJump-Majorants.tar.gz
  fi
  cd "$MAJ"
  sha256sum --quiet -c SHA256SUMS
)
if ! test -e "$DROOT/mathlib/.lake/build/lib/lean/Mathlib.olean"; then
  (cd "$DROOT/mathlib"; lake exe cache get Mathlib)
fi
bash stock.sh
export FJM_DEPS="$DROOT"
export FJM_CODING_ARCHIVE="$parent/incoming/FirstJump-Coding-private-ae041b1.tar.gz"
export FJM_JPCUBE="$A43/stock/JPCube.lean"
(
  cd "$MAJ"
  bash build.sh
  bash coding-check.sh build
  sha256sum --quiet -c evidence/Objects.sha256
  sha256sum --quiet -c evidence/CodingObjects.sha256
)
bash providers.sh
bash minima.sh
bash transfer.sh
