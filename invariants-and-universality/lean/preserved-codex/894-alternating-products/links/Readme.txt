Section 8.9.4 nominal linkage checks
Ordinary.lean and Ordinary.txt are the unchanged client and transcript from the base run. Link.lean is byte-identical to wm/Link.lean.in. Link.txt is the sole internal client run with the 17-object delta over the verified base. Identity.txt records both Lean exit codes. No imported theorem was rebuilt.
The login shell itself returned 1 on logout after recording Lean exit 0. An independent empty shell test with set -eu and exit 0 reproduced this status and traced it to /usr/bin/clear_console -q during logout.
The two clients check the stated applications of retained theorems. RetainedAxioms.txt identifies prior named checks of the underlying endpoints. This packet contains no fresh kernel replay.
