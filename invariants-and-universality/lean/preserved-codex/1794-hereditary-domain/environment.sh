#!/bin/bash
# Original path layout used by the host. See manifests/public.tsv for portable selectors.
export PATH=original-workspace/lean-4.35.0-linux/bin:$PATH
export LEAN_NUM_THREADS=2
export LEAN_PATH=original-workspace/eval1794/release/clean:original-workspace/domain1794/clean:original-workspace/internal1794/final/objects:original-workspace/face1794/objects:$(printf '%s:' original-workspace/proof/.lake/packages/*/.lake/build/lib/lean)
