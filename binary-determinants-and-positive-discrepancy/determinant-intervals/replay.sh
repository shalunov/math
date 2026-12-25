#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
date -u
lake env lean --version
git -C .lake/packages/mathlib rev-parse HEAD
sha256sum BinaryRange.lean Check.lean
echo '$ lake env leanexport Check -- BinaryRange.theorem1_3 IntervalCheck.exact_statement IntervalCheck.explicit_inverse > .lake/interval.export'
lake env leanexport Check -- BinaryRange.theorem1_3 IntervalCheck.exact_statement IntervalCheck.explicit_inverse > .lake/interval.export
echo 'exit 0'
wc -lc .lake/interval.export
sha256sum .lake/interval.export
echo '$ lake env leanchecker --from-export .lake/interval.export'
lake env leanchecker --from-export .lake/interval.export
echo 'exit 0'
date -u
