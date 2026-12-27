#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c --quiet SHA256SUMS
sha256sum -c --quiet source.sha256
sha256sum -c --quiet receipts.sha256
sha256sum -c --quiet objects.sha256
