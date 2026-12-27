# Skolem closure on the original interpreted sequence

The sole new source is src/IUActualRelativeSamePointSkolem.lean. Its direct
import IUActualRelativeInterpretedTail has Git blob
22749ca469eebc126b70a644db8fe71fd7a53245 at shalunov/math commit
b3df3c6d7c5d60b0d4afee15648300e2cbe824fe under
invariants-and-universality/lean/preserved-codex/13b3-relative-interpreted-tail/src/.
The public source was verified byte for byte. evidence/ordered.tsv retains
the original public origins, byte counts, source hashes, Git blobs and
object hashes in dependency order, with 24 frozen providers followed by
the new module. The following two files were also independently matched at
59295ab08e2ee6b8c3cbe7c04fcdb4f707dea208 under
invariants-and-universality/lean/preserved-codex/13b3-coherent-relative-order/src/.

* IUActualRelativeLevelGraph.lean 07f3733382f3660200988eea09b9d88a0ddaaea8
* IUActualRelativeCoherentOrder.lean 440101361b7de704068381527d4a84de9ed3c7a2

## Conditional scope

Geometry-of-Measure-Extensions.tex at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9,
lines 3592–3601. Namespace IU.CardinalFoundation.Relative.Internal.World.
The original World W includes LevelObservation, inaccessibility, the
printed goodness hypothesis and the bound on W.A. Write XA for
W.level A W.κ.ord. The packed application takes E on d.ToType, r : d.ToType,
A ⊆ γ.toZFSet and W.A = TwoTracks.pack E r γ A.

* decodedExpansion builds Selectors and a SourceExpansion for XA from
  the decoded level graph and order. The ordinal marker witnesses
  nonemptiness. No point sequence is chosen in this construction.
* pointName, pointName_spec and pointName_below give the literal ordinal
  names through γ on the decoded carrier and their common upper bounds.
* generatedAtPoints takes the supplied p in W.X, q in XA, equality of
  their underlying sets at every index, EarlyPoints for q, and the bounds
  A ⊆ γ.toZFSet and γ < W.κ.ord. Its bank is defined by SourceExpansion.bank
  with q's tail law. The result includes the point identity, Generated,
  the matching unary symbol and evaluation at any original cut. Closure
  under all selector applications uses FunctionGraphs.closed and early.elem.
* evalAtPoint applies Bank.eval_before to the finite support. The conclusion
  for any supported value is membership in W.level A i and rank below i.
  An ordinal value is therefore an element of the identical point q(c).
* packedSkolemCuts uses packedEarlyPoints once and obtains γ < W.κ.ord
  from an actual cut. For each c the same i witnesses both elementary cuts,
  the packed, decoded and bank point equalities and the term bounds.

Truth coding, well-foundedness, remarkability, sharps, forcing and entire
numbered statements are outside this checkpoint.

## Verification

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
Strict trust-zero compilation with both implicit options disabled, warnings
fatal and kernel checking enabled, native compilation, fresh named kernel
replay of only this module and the separate axiom audit all exited zero.
The audit names all seven declarations and expands all six theorem proofs.
The axiom union is propext, Classical.choice and Quot.sound.
Validation also checked the expanded dependencies and single use of
packedEarlyPoints. The original paths are recorded in the scripts.

SHA256SUMS lists all original checkpoint files including four generated
outputs retained only on the build computer. ARCHIVE-SHA256SUMS covers
every other archive member. All archive members are text. No compiled
artifacts, caches or prior sources are included.
