#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c --quiet frozen.sha256
sha256sum frozen.sha256
cd ../Spacer
for f in SHA256SUMS source.sha256 objects.sha256 receipts.sha256 frozen.sha256;do sha256sum -c --quiet "$f"; done
sha256sum SHA256SUMS source.sha256 objects.sha256 receipts.sha256
test "$(git hash-object --no-filters src/FSNames.lean)" = cd286b69636d4998d3387284445d2d804e2cd05d
test "$(git hash-object --no-filters ../Continuation/src/IUDecoration.lean)" = 255e5863d6ce5918621d88cecdc1b3626dd346ba
echo PASS original manifests, seven modules, FSNames and IUDecoration
