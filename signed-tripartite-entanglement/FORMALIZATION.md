# The all-length theorem in Lean

**A list of k additional states can represent at most k of the antisymmetric purifications.** The list may contain mixed states. Bell pairs shared by any two laboratories and GHZ states of arbitrary ranks are available as further currencies without counting toward k. The bound is sharp: choose k members of the family as the list.

The [statement](SignedChallenge.lean) gives all register layouts, matrices, and quantifiers. Its two targets are `Signed.Operational.mixed_catalogue_all_lengths` and `Signed.Operational.no_finite_signed_catalogue`. The former proves the rank bound and the latter excludes a finite list for all dimensions.

## Reading the contract

- A label denotes either a purification Ω_d (d ≥ 3), a maximally entangled pair or GHZ state of any rank ≥ 2, or an arbitrary normalized entry of the additional list. The purification uses the normalized antisymmetric projector as an AB-by-C coefficient matrix. Charlie holds d² coordinates, of which the antisymmetric subspace has dimension d(d−1)/2. This is the paper's purification with a local change of coordinates and unused dimensions.
- `Contract` asks for limiting rates x and y in a reversible exchange. Their difference is one chosen purification minus signed real amounts of the currencies and the list. A negative amount moves to the other side. A common finite stock, growing linearly in the block length, may appear on both sides. Physical copy counts are nonnegative integers, so x and y are nonnegative even though their differences need not be.
- `AllLengths` requires convergence of counts divided by n and vanishing error through **every integer block length** n. The two directions may round differently, with no prescribed convergence rate. The union of labels used by each direction is finite. `product` groups all copies at each laboratory so operations can act collectively across the block.
- `Implements` requires product Kraus operators with a trace-preserving completeness identity. For target Y and actual output Z it requires Y ≤ Z + Δ with Δ positive semidefinite of trace at most the error. For normalized states the least such error is half the trace norm of Y−Z: take its positive part, or test against the projector on its positive spectrum. This condition concerns the whole output, not separate marginals.

The formal statements do not include an independent sublinear auxiliary supply. The paper's pure-state argument for independently chosen subsequences, its continuity step, and its numerical example are not compared claims. The formalized class is separable channels. The implication for LOCC uses its standard inclusion in that class.

## Proof map

1. [SignedTest](SignedTest.lean) bounds one-shot conversion fidelity using a family of partial-transpose witnesses, singular-value truncation, and weighted Hölder inequalities.
2. [SignedPrices](SignedPrices.lean) calculates the witnesses for the purifications, pairs and GHZ states. Their values on the purifications are linearly independent modulo contributions of pairs and GHZ states.
3. [SignedTrade](SignedTrade.lean) constructs block exchanges, including integer rounding and recycling of common stock. It also proves an algebraic extension result for prices on tested states.
4. [SignedRank](SignedRank.lean) combines the bounds and exchange operations to rule out any signed trade that violates the prices. Linear independence gives the rank obstruction.
5. [SignedSolution](SignedSolution.lean) identifies these internal exchange operations with the explicit statement.

The matrix and register lemmas come from the [companion Lean project](../tripartite-entanglement/Solution.lean) in this checkout. Its nonnegative-rate conclusion is not a hypothesis of either theorem. Build from the repository checkout so the sibling dependency remains at the same revision.
