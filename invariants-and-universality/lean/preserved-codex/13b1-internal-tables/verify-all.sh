#!/bin/bash
set -euo pipefail
sha256sum -c MANIFEST.sha256
bash verify.sh
bash verify-bridge.sh
