# What Lean proves

Read [Challenge.lean](Challenge.lean) for the complete statement and [Solution.lean](Solution.lean) for the proof. The single entry point is `MREGS.no_finite_mregs_with_assistance`. Its first conclusion is the strong converse of [Theorem 1](tripartite-entanglement.pdf#page=1). Its second strengthens the assistance bound at the end of the note.

## Operational statement

Give the three laboratories an arbitrary finite catalogue of pure states. Each state may use different local dimensions. For every sufficiently large $d$, compare $n$ copies of the specified purification of the antisymmetric state with products of catalogue states. The integer counts used for formation and recovery may differ: only their limiting rates per target copy must agree.

**There is a fixed direction and a number $\gamma>0$ such that, for every sufficiently large $n$, every allowed channel in that direction has squared fidelity at most $2^{-\gamma n}$.** The same bound holds even with an extra input state of total Hilbert dimension at most $2^{\gamma n}$. This state can be mixed and entangled across the three laboratories. It is independent of the input being converted and need not be returned. The exponent can depend on the catalogue, $d$, rates and integer sequences.

- **States.** `hs` is the sum of the squared absolute values of the coefficients. Its value is 1 on each catalogue state. The first matrix index groups Alice and Bob; the second is Charlie's. The matrix of `omega d` is the antisymmetric projector divided by the square root of its rank. Charlie's orthonormal labels are the antisymmetric vectors $(|ij\rangle-|ji\rangle)/\sqrt{2}$ for $i<j$, embedded in a $d^2$-dimensional space. The remaining directions have zero amplitude. The lemma `omega_purifies` identifies the Alice–Bob marginal.
- **Copies.** `stock` and `target` tensor the coefficients and group all copies by laboratory. `Rates` is ordinary convergence of copy counts divided by $n$, which forces nonnegative rates.
- **Channels.** `triK` has the form $K_j=R_j\otimes W_j\otimes H_j$, with no tensor restriction **within** a laboratory. The number of Kraus operators is finite and arbitrary. `TP` is $\sum_j K_j^\dagger K_j=I$. The squared fidelity is the trace of the product of the pure target projector and the output density matrix. `extendedK` groups each laboratory's additional registers with its original ones. The physical definition uses the ordinary, untransposed Charlie factor; `fidelity_iff_channel` proves the equivalent branch-amplitude expression used internally.
- **Scope.** Every LOCC channel is separable, so the result excludes reversible LOCC generation as well. The formal statement quantifies over separable channels directly; it does not define a language of LOCC protocols or address signed resource rates.

## Proof guide

The proof formalizes the transfer inequality (`separable_transfer`), the global antisymmetric overlap estimate (`anti_overlap`), and the partial-transpose majorant (`target_ppt`). It combines them using typical Schmidt subspaces (`transfer_asymptotic`). Instead of testing one type of resource at a time, `test_amplification` builds one joint test with exponentially small errors. The incompatible rate inequalities give `finite_mregs_impossible`.

The assistance argument uses the operator inequality $\sigma\le I$ for density matrices. Expanding the identity in the product basis gives a sum over ordinary unassisted channels, one for each auxiliary basis vector. The overhead in squared fidelity is therefore at most the total ancillary dimension. Halving the unassisted exponent proves the two simultaneous bounds.

## Reproduce

Use the pinned Lean and Mathlib versions in this directory:

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

The single placeholder in the Challenge is the theorem to check. The Solution does not import the Challenge or use any placeholder. To inspect the proof's axioms run:

```sh
printf 'import Solution\n#print axioms MREGS.no_finite_mregs_with_assistance\n' | lake env lean --stdin
```

The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.
