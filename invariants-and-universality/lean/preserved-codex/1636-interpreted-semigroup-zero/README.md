# §16.3.6 — An interpreted extension of the locked-row product

**Checked partial result. The numbered theorem remains open.** See the [printed crosswalk](CROSSWALK.md) for the boundary, including relative consistency and the outstanding algebraic and cycle assertions.

The principal theorem is [IU.Model1636.Extension.successive_extension](src/IU1636Extension.lean#L37). From the original Steps.GroundGCH it retains the entire [Integral.successive_integral](https://github.com/shalunov/math/blob/04ce8e40df2a095b083381e3c15c0122e96a03a2/invariants-and-universality/lean/preserved-codex/1636-integral-universal-tensors/src/IU1636Integral.lean#L53) result and produces [Interpreted](src/IU1636Extension.lean#L9) for **every** ultrafilter on that same nontrivial PosetRO (Pair F e). The interpreted universe may be externally nonstandard. No genericity or countable completeness of the ultrafilter is used.

## Reuse

Import IU1636Extension for the model. The namespace is IU.Model1636.Extension. The smaller module [ExtensionFace1636](src/ExtensionFace1636.lean#L15) exposes the following head for §16.3.4(b).

    projection (h : Mixed.Calculation L F e W)
      (U : IU1632.Ultra (PosetRO (Pair F e))) :
      Arithmetic U ∧ FSigmaSquare U

The stronger [interpret](src/IU1636Extension.lean#L26) takes the same arguments and proves Interpreted U W. Its decoder field gives the exact graph equation for readRows (test W) on the two real-name inputs. The named Fσ test is unchanged. Arithmetic uses internal bijection graphs and checked cardinals. The additional ordinals, regulars, indices, sequences and table fields verify the literal cardinal and ordinal interpretations. The source SHA-256 values are listed in [sources.tsv](sources.tsv).

## What the proof does

1. Quotient every Easton W-name by Boolean equality selected by U. Use the mixing maximum principle for existential witnesses. [truth](src/ExtensionCore1636.lean#L84) applies to every EastonBV.SetFormula with parameters. [zfc](src/ExtensionZFC1636.lean#L26) proves the membership axioms and the full separation and replacement schemes. The other new files prove collection, choice, foundation and minimality of ω.
2. Interpret every graph as a set of ordered pairs. Show that arbitrary internal real-valued square graphs can be read by the donor. Return internal graph witnesses for both label maps. Construct one set of open complements and prove openness for mixed indices. Membership in the bit tests is a countable union of closed conditions in the interpreted Cantor square.
3. Transfer full internal powersets, cardinal preservation, regularity and succession. A variable smaller ordinal is treated piece by piece by actual partial covers. Read the decoder's index order as the model's ω. Code every internal sequence by a single real using a meet over all indices before taking the quotient.
4. Descend the very same matrix of guessing ladders to an internal graph. An arbitrary internal club implies the original Boolean club value. A mixed index selects one row whose entire range lies in the club.
5. Use one bit of the decoder to represent all binary tables on any internally embeddable set. Establish Borel membership using all internal σ-algebras containing the opens. Separately prove Kunen using arbitrary internal σ-algebras containing the rectangles. Each pulled-back finite cylinder splits into two predicates. Countable unions include every mixed natural slice.
6. [ExtensionAmbient1636](src/ExtensionAmbient1636.lean#L47), [ExtensionArity1636](src/ExtensionArity1636.lean#L38) and [ExtensionGround1636](src/ExtensionGround1636.lean#L67) check three limits of direct transfer. Only the first two use the additional IntegralTransport1636 donor.

## Reproducibility

Lean 4.35.0 at eb6cafb7290e8bd5f2937522d8d804f58f02bafc and Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. The [ordered public provider manifest](imports.tsv) gives module, commit, repository path, Git blob, exact source and checked object SHA-256 and implicit-parameter flags. All 702 provider modules were reused from checked objects. No unpublished provider is required.

| shalunov/math revision | Modules |
| --- | ---: |
| 8d34d2becf0b68072f8eb133f99b943511be3470 | 602 |
| 96bf4fb66e475191591f1e49dc3e75e42d60847f | 38 |
| 4d3418afcdedde0bde5ea40c396ef0a2caff0896 | 20 |
| 265dd0c9f76c02ae0d8b48407390cf02c7fb5376 | 15 |
| 04ce8e40df2a095b083381e3c15c0122e96a03a2 | 27 |

[order.txt](order.txt) orders the 44 proof files. [sources.tsv](sources.tsv) also includes the final audit. [direct-imports.tsv](direct-imports.tsv) records every direct import. The raw logs under receipts include silent strict successes and separate verbose leanchecker replays for each new module. [The full audit](receipts/AuditExtension1636.log) prints the exact heads, definitions and upstream receiver types. Lean.collectAxioms checked [549 declarations](receipts/axioms.tsv) against propext, Classical.choice and Quot.sound. The recorded shell scripts show the original working directories and commands. No object file is distributed.

Run `python3 verify.py` from the extracted package. Supply `--objects DIR` once per pinned object directory in search order to check object digests. Pass `--checkout REVISION=PATH` for any public source root. Optional `--replay --objects DIR --stock-path PATH` strictly checks the new sources and replays them in separate processes. The stock path must be the colon-separated library search path for the pinned Lean and Mathlib installation. The replay writes to a fresh directory and leaves the original receipts intact.
