#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c Source.sha256
printf 'Verified source digests (no Lean invocation).\n'
