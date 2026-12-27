#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c --quiet frozen.sha256; sha256sum frozen.sha256
for d in Replacement Spacer Nested Continuation; do
 (cd "../$d"; for f in SHA256SUMS source.sha256 objects.sha256; do sha256sum -c --quiet "$f";done; sha256sum SHA256SUMS source.sha256 objects.sha256)
done
test "$(git hash-object --no-filters ../Replacement/src/BRNames.lean)" = b28fce313c09fa57b70e9cdeeb0d8d16ef48c81e
test "$(git hash-object --no-filters ../Spacer/src/FSNames.lean)" = cd286b69636d4998d3387284445d2d804e2cd05d
test "$(git hash-object --no-filters ../Nested/src/NTNMatch.lean)" = ba1c35bd290975cd6c0c969ead4c41a901bc8ea9
echo PASS
