#!/usr/bin/env bash
# Rebuild three external packages from private, unmodified source directories.
# PUBLIC names the "build" directory of the Scalar public provider closure.
set -euo pipefail
cd "$(dirname "$0")"
project="$PWD"
dst="${UPSTREAM:?Set UPSTREAM to a new object directory}"
mkdir -p "$dst/FirstJump"/{Coding,Scalar,Majorants} "$dst/Gametheory"
dst="$(cd "$dst" && pwd)"
base="$(cd "${PUBLIC:?Set PUBLIC}" && pwd)"
coding="$(cd "${CODING_SRC:?Set CODING_SRC}" && pwd)"
scalar="$(cd "${SCALAR_SRC:?Set SCALAR_SRC}" && pwd)"
majorants="$(cd "${MAJORANTS_SRC:?Set MAJORANTS_SRC}" && pwd)"
for src in "$coding" "$scalar" "$majorants"; do
  (cd "$src" && sha256sum --quiet -c SHA256SUMS)
done
(cd "$base" && sha256sum --quiet -c "$project/public.sha256")
export LEAN_PATH="$dst:$base:${LEAN_PATH:?Set LEAN_PATH to pinned Mathlib}"
compile_group() {
  local src="$1" name="$2" mod
  shift 2
  for mod in "$@"; do
    echo "Checking FirstJump/$name$mod"
    (cd "$src" && lean -j2 -DwarningAsError=true -o "$dst/FirstJump/$name$mod.olean" "FirstJump/$name$mod.lean")
  done
}
if [[ -n "${REUSE_ORIGINAL:-}" ]]; then
  (cd "$REUSE_ORIGINAL" && sha256sum --quiet -c "$project/upstream.sha256")
  cp -R "$REUSE_ORIGINAL"/FirstJump/{Coding,Coding.olean,Scalar,Scalar.olean} "$dst/FirstJump/"
else
  compile_group "$coding" Coding /Hilbert /Analytic /Schedule /Vertex /Fresh /Condition /Tapes /Degree ''
  compile_group "$scalar" Scalar /Polynomial /Volume /Grid /Binary /Moving /Tests /Certificate /Graph /Projection /Minimum /Support ''
fi
# The monograph defines PFun. Importing all of Mathlib would also bring
# Mathlib.Data.PFun, which collides with IUPrintedFiniteSupport871.
# Keep the original source intact. In temporary copies only, replace
# three "import Mathlib" lines with explicit imports for the vendor.
stage="$dst/source"
mkdir -p "$stage/Gametheory"
cp "$majorants/vendor/Brouwer/LICENSE" "$stage/"
for mod in Simplex Scarf PathComponents ScarfPath Brouwer Brouwer_product; do
  echo "Checking Gametheory/$mod"
  sed -e "/^import Mathlib$/r $project/Brouwer.imports" -e '/^import Mathlib$/d' \
    "$majorants/vendor/Brouwer/Gametheory/$mod.lean" >"$stage/Gametheory/$mod.lean"
  (cd "$stage" && lean -j2 -o "$dst/Gametheory/$mod.olean" "Gametheory/$mod.lean")
done
(cd "$stage" && sha256sum --quiet -c "$project/staged.sha256")
compile_group "$majorants" Majorants /Cube /Approximation /Ball /Trim /Constraints /Family /Events /Prefixes '' /Coding
(cd "$dst" && sha256sum --quiet -c "$project/compatible.sha256")
echo "All upstream objects match"
