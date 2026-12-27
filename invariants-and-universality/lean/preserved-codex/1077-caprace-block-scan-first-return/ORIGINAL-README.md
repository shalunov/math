# §10.7.7 Caprace incidence • first return within a block

The new declarations live in `IU1077.Cap.Development.Incidence.Sewing.Pattern`.
For an original address a, the successor permutation on its own block acts on
the occurrence site a. The first positive time at which it visits a free
occurrence is unique. Its destination is site (sigma a).

## Mathematical contents

- IU1077ScanPositions defines scanAt by iteration of blockNext alone. It proves
  the corresponding permutation power formula, bounds within the original
  face block, and the local criterion for FreeOcc from local_layout and
  local_mates.
- IU1077ScanWrap computes the scan from rim 2 of a face of stem width w.
  For k from 0 to w inclusive the local slot is w+2+k. For k from w+1 to
  2w+1 inclusive it is k−(w+1). All visited slots are distinct, with only
  the endpoints free. The proof gives the absolute occurrence offsets.
- IU1077ScanStems reads the rear positions in order w−1 down to zero and
  the front positions in order zero up to w−1. For each physical stem t,
  its rear and front appear at w−t and w+1+t. The positions are distinct.
  The proof checks the actual bank mates, ports, and reverse arrows. There
  is no intermediate position when w is zero.
- IU1077ScanReturn and IU1077ScanCases prove minimality and the destination
  in every block. Rim sides 0 and 1 take one step. Exterior sites take one
  step to cyclicPrev of the original index, including wrap and singleton.
  The empty perimeter supplies no exterior address.
- IU1077ScanHistory characterizes finite histories by local tests on the
  initial occurrence, positive time, blockNext steps, free terminal and
  absence of earlier positive free hits. These tests force the whole
  history, time and destination.
- IU1077ScanWire orients the original crossed survivor wire in either
  direction with actual stroke and flag readback.
- IU1077ScanBoundary and IU1077ScanSlices give a single indexed boundaryRun.
  Its first slice goes from (site a, false) to (site (pair a), true) along
  the crossed wire. Its second slice starts at this same after flag and
  visits the before flag at each subsequent blockNext occurrence up to
  (site (rho a), false). The second projection onto occurrences satisfies
  BlockHistory, with the intermediate stems read in boundary_stems. Only
  the scan endpoints are compared by pre_sigma. The separate root tag is
  excluded at every position, including local slot zero.
- IU1077ScanReadback bundles block_first_return, block_wrap_itinerary and
  crossed_block_scan. This finite computation gives no arbitrary quotient
  converse, additional raw identifications, root merge, topology,
  embedding, curvature, group existence or completion of §10.7.7.

## Inputs and checks

The immutable direct import IU1077WireReadback has Git blob
`7fc3630da731e757f740ca13adc6d162b829a519` in shalunov/math at
`ef7d5804cd4b747b4ac8b1be34a1c6f8199d1ab0`. The earlier source tree
and original receipt identities are recorded in wires-inputs.tsv.
Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
are pinned in toolchain.txt. The input inventory and frozen log bind
274 prior objects, with 100 nominal source checks. ScanHeads and heads.log
record the direct type checks. Prior proofs were left unchanged.

The Git tree of src is `4e890aaa5b97fe97a918243f680d71e48515842c`.
The order file lists ten new mathematical modules followed by Audit1077Scan.
The receipts include the original trust-zero warning-fatal builds and
separate named leanchecker runs for all eleven modules. Audit1077Scan.compile
includes 72 named theorem reports and 193 expanded declaration checks.
The allowed axioms are propext, Classical.choice and Quot.sound. The
source, object, import, compiler and kernel identities are in sources.tsv,
receipts/inputs.tsv, receipts/imports.tsv and receipts/checked.tsv.

Run `sha256sum --check --strict SHA256SUMS` and
`python3 verify-receipts.py` from the extracted directory to check the
archive contents and receipt bindings without invoking Lean. Original logs
retain the build machine paths. To reproduce compilation in a separate
clean working directory, place src, order and verify.sh there, select the
pinned lean and leanchecker on PATH and set LEAN_PATH to the frozen
provider and Mathlib object closure. Run `bash verify.sh` there. This
package contains only the new sources and evidence, with no binary objects.
