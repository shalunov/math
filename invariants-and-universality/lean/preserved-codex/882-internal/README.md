# §8.8.2 · Internal degree laws and the two strictness arguments

Partial formalization on IU823FO.Model, with arbitrary internal omega.
The proposition IU882.Statement is type-checked. The requested
printed_common_strict_upper_bound_8_8_2 is open. There is no declaration
claiming that result.

## What the source establishes

* IU882Statement defines the objects and the whole proposition. A graph
  has a specified domain and no additional pairs. Evaluation uses read,
  which takes a unique ordered-pair value. The arbitrary Sets.app field
  is never used. Each quantifier in Projects tests every internal subset.
  The measure-one predicate uses open covers of the complement with
  dyadic budgets. At each internal depth k the covered strings, times
  the n-bit strings, inject into the k-bit strings. This tests every
  finite truncation of the open cover. Comeager uses one real coding a
  sequence of dense open sets. The row pairing covers all coordinates
  bijectively. The parameter graph can have domain any initial segment
  of the model's omega or omega itself.
* IU882Machine and IU882Diagonal enumerate partial outputs of internal
  finite machine programs. Uniqueness and separation yield escape
  from any given Turing lower cone.
* IU882Predict, IU882NoSmooth and IU882ConeLaw use one internal
  prediction game. The first player chooses a bit position and the
  second predicts a bit of a real-valued degree map. Against either
  strategy one can prescribe the degree above its code, with a first
  move hardwired. A winning second player therefore gives simultaneous
  bit agreement on a cone. This proves nonsmoothness with no definability
  restriction on the internal invariant. Applying the same argument to
  characteristic functions constructs Martin measure. real_code produces
  an internal open code for a given locally continuous graph.
* IU882Quotient, IU882Interleave, IU882Graphs and IU882Arrays establish
  quotient identities, interleaving with its inverse, graph descent
  without a choice of representatives, total extension off an injection's
  image, the finite-prefix computation and all translated output graphs.
* IU882RK, IU882Tensor and IU882Transport construct ordered products,
  projections and pushforwards in M. induce_injection requires an actual
  reduction. IU882Commute proves self-commutation descends along all
  internal RK maps. The two orders disagree on degree comparison for
  Martin measure. This rules out reverse maps from self-commuting laws.
* IU882Avoid, IU882Leading and IU882Obstruction use the category
  projection and its independence from the leading factor. If Martin
  projected onto this product, composing with the projection back to
  Martin would give an image dominating the input on a cone, by the
  public §8.2.3 applied to its actual lower-ideal field. For each fixed
  first coordinate the possible category outputs on that lower cone
  are internally enumerable. An atomless self-commuting category law
  avoids those values. This contradicts the asserted projection.
* IU882Transfer.strict_product proves strictness over all the printed
  lower laws on the threefold product for any suitable factors.
  relocate preserves all strict quotients at once along any injection
  from Q, using the same carrier map for every lower law.

## Exact open obligations

1. Prove IU882.CJMST M from AD M. Conley, Jackson, Marks, Seward and
   Tucker-Drob, *Hyperfiniteness and Borel combinatorics*, Theorem 1.8,
   assert the reduction to the quotient of E0 and even a Borel witness.
   Their §3.4 defines an ultrafilter by the second player's winning sets
   on the single-orbit free-group space, then uses hyperfinite coding.
   There is no proof here that those winning sets form an ultrafilter
   or that this space admits the required internal quotient transport.
2. Prove IU882.Embedding M from AD M. The nonsmoothness proof and
   coding and injection lemmas do not produce the continuous reduction
   E0 → Turing equivalence. No transfer from L has been assumed.
3. Establish IU882.CategoryFubini M and IU882.RandomFubini M on all
   internal events. These require ultrafilter existence for the indicated
   laws and self-commutation. Category/fair cross-commutation is not used.

All four names are propositions. None has an assumed proof. After
solving them, apply martins_law, strict_product, real_code,
induce_injection and relocate to finish IU882.Common.

## Reproduction

Use a fresh extraction with Lean 4.35.0 on PATH. Run
`python3 bootstrap.py` and `bash verify.sh`. The bootstrap retrieves
only the public imports pinned in provider/source-order.tsv, checks each
Git blob and SHA-256, then builds imports in manifest order. The local
source delta is src/. No imported source or binary is bundled.
sources.tsv records direct imports and hashes. modules.txt lists the new
files in checked order. The receipts directory contains per-module Lean
trust-zero checks with warnings as errors, separate named stock
leanchecker runs, and the head and axiom report in IU882Audit.strict.log.
These receipts apply to the listed declarations only.

## Source and receipt binding

The [source manifest](sources.tsv) binds all original source identities. The [immutable public provider order](provider/source-order.tsv) lists the 28 unchanged providers; these are not copied into the repository a second time. All 19 named strict and kernel receipts are under [receipts](receipts/). The original audit verifies 16 named declarations with only standard axioms. Sources and receipts are unchanged; publication did not rerun them. This is not the full printed theorem.
