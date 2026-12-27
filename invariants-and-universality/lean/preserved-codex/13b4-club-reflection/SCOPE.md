# Elementary cuts, club truth and the decoded predicate in §13.B.4

**Checked component. The numbered lemma remains open.** The new endpoint is `IU.CardinalFoundation.IUActualIndiscernibleClubTheory` at line 1588 of `src/IUActualIndiscernibleClubTheory.lean`. See `CLUB-MANIFEST.json` for the six sources in order and their pins. The other declarations are in `IU.CardinalFoundation.IndiscernibleClub`.

[The smaller concrete upper cardinal](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L3575-L3628) asks whether the stated goodness at an inaccessible κ implies that Vκ satisfies that every set has a sharp. The full TeX file has Git blob da972ca469bce352e9ab5ee6363e88fdb1e833f6. [Recent coverage](https://github.com/shalunov/math/blob/6942d50582e4eff0cf241a90741c523e02d4bcdc/invariants-and-universality/lean/Recent-coverage.md) records the preceding internal tests.

## What the comparison establishes

The proof uses the original membership language, parameter valuation, term equality quotient, collapse and rooted transitive closure. In the endpoint x belongs to the actual von Neumann stage Vκ. A is the bounded ordinal predicate coding x and the graph on the whole least transitive set containing x. The extra ordinal marking used to obtain good points for A is handled by the existing same-stage calculation. The two full structures use their own predicates throughout.

| Manuscript | New source | Checked inference |
| --- | --- | --- |
| 3575–3590 | 740–1020 | `marked_inner` takes the good sequence after removal of the marker. It gives the literal restricted predicate, elementarity and the same tail. Relativization guards every quantifier and replaces each inner predicate atom by membership in a fixed parameter. The domain of any such definition at a cut is the intersection with the large domain. The early version uses an earlier ordinal. The club version `inner_cuts` uses any element of the earlier level. |
| 3592–3605 | 22–238, 399–737 | Move both finite supports together and transfer the low value at the lower placement before using remarkability. This proves continuity at every limit generator. Transfer each function graph on its actual argument terms and output term. The Skolem test set agrees with truth on increasing tuples from some closed unbounded set and is independent of the bank for fixed function interpretations. |
| 3606–3616 | 1023–1034, 1588–1684 | Reuse the checked countable-support theorem, named readback, collapse and internal witnesses at every length below κ. The same bounded theory is read by membership satisfaction on every admissible placement, including empty tuples. |
| 3618–3625 | 130–393, 535–582, 1380–1570 | The external κ-length collapse is the full level for A. On a closed unbounded set the length-a hull is precisely level A a. Every earlier parameter is available for tail comparisons. There is a small graph reducing all Skolem tests to relational queries. One club works simultaneously for all queries for A. No unbounded club or full structure is put into Vκ. |
| 3626–3628 | 1041–1376, 1490–1498, 1588–1684 | For the decoded x, collect witnesses for all finite questions over each small stage and close under the resulting bounds. At a club of b, level x b is elementary in level x κ. The marked membership test on this very stage agrees with full truth for the same assignments. For every ordinal name bound below κ, a bounded set of query codes in Vκ records exactly the full club truths, equivalently the truths tested by the rooted membership formula on a club of these small x-levels. The two opposite answers cannot both hold. |

The club quantifiers in `Query.stages`, `Query.full` and `ClubTruth` are external. `Holds` evaluates the specified membership formulas on actual elements of Vκ. The test with the decoded set as predicate uses the original width, rooted graph and address maps. The common club intersects the elementary cuts for x with the fixed generator cuts for A. Only A has the simultaneous moving-tuple conclusion in the joint theorem.

## Open obligations

1. The checked imports do not contain `IU.CardinalFoundation.relConstructibleLevel`. They expose `Relative.LevelObservation` for a supplied level operation. Its zero, definable-successor and limit equations must be instantiated for the genuine C07 levels. The Skolem branch still requires `Relative.LevelGraph level A (level A κ.ord)` and `Relative.DefinableOrder A (level A κ.ord)` in the very same structure. Their full types appear in the audit.
2. For an arbitrary set x, transfer of moving-tuple indiscernibility to its true hierarchy remains open. The definable-domain calculation needs an actual definition and an available earlier parameter. The reflection argument compares a fixed tuple across stages, so it does not decide every x-query. No equality of the two hierarchies is assumed.
3. An intrinsic syntax characterization and the complete internal sharp criterion remain open. The membership results concern the verified syntax and actual witnesses. No whole theorem or consistency claim is made.

## Verification

`receipts/06-club/gate.in` and `gate.log` contain the import checks. `prior.sha256` and `strict.log` identify the preserved providers before and after compilation. The new module alone was built twice with zero trust, kernel checking enabled, automatic implicits disabled and warnings as errors. Both named kernel replays and the byte comparison passed. No earlier module was rebuilt or replayed.

The successful audit uses `audit.commands` and `audit.log`. All 78 public theorems depend only on standard axioms. The initial audit attempt used an unsupported pretty-print option. Its log is retained separately as `audit-unsupported-layout.log`. Only the display option was removed from the audit, with no change to the frozen source or objects. The original five-provider manifest and receipts retain their original path references. `CLUB-MANIFEST.json` describes the whole handoff and records the public source pins. No compiled artifacts are included.
