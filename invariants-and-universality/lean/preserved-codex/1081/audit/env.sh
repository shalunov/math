#!/usr/bin/env bash
# Source from Bash with the pinned Lean toolchain on PATH.
#   source audit/env.sh /path/to/mathlib [built-work-directory]
# The optional directory adds only the isolated outputs of strict.py.
_iu1081_env() {
  local mathlib work package
  mathlib=$(cd -- "${1:?source audit/env.sh MATHLIB [WORK]}" && pwd -P) || return
  export IU_MATHLIB="$mathlib"
  export LEAN_PATH="$mathlib/.lake/build/lib/lean"
  for package in "$mathlib"/.lake/packages/*; do
    if [[ -d "$package/.lake/build/lib/lean" ]]; then
      LEAN_PATH+=":$package/.lake/build/lib/lean"
    fi
  done
  if [[ -n "${2:-}" ]]; then
    work=$(cd -- "$2" && pwd -P) || return
    LEAN_PATH="$work/new:$work/public:$LEAN_PATH"
  fi
}
if _iu1081_env "$@"; then
  unset -f _iu1081_env
else
  unset -f _iu1081_env
  return 1
fi
