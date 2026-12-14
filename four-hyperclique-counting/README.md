# Deterministic 4-Hyperclique Counting in O(n^3.731) Time

**Model:** strict indexed arrays with random access and $O(\log(n+1))$-bit
words. The bound includes array construction, a polynomial charge for
addressing and arithmetic, and the computation of the size-dependent
parameters. It is not a timing guarantee for a compiler or a physical RAM.

## Ordinary counting

Given $n$ points and a set of allowed triples, how many groups of four
points have all four of their triples allowed? Each such group of four
distinct points is called a **4-hyperclique**.

For instance, all four triples on vertices 1 through 4 give one group.
Adding the triple 1, 2, 5 alone gives no new group. If instead all ten
triples on five vertices are present, the answer is five. Checking every
group separately takes order $n^4$ tests.

[FourHyperclique.counting](Challenge.lean) gives one deterministic algorithm
for all $n≥1$. On a dense $n^3$-bit input it returns the **exact** answer in
$O(n^{3.731})$ time in the model above. Only increasing triples are read as
edges. The return value counts increasing quadruples, so each group counts
once. The design is finite: a fixed list of natural numbers, three maps of
finite sets, and a finite table of integer coefficients. There is no program
or table supplied afresh at each input size.

[Chan, Itakura, Ma and Yu, Problem 2.1 and Theorem 2.8](https://arxiv.org/pdf/2611.06813#page=6)
give a deterministic $O(n^{3.957})$ benchmark for the four-table problem.
Here the exponent is smaller; the proof below specifies exactly what it
charges rather than asserting equivalence between machine models. The
constants can be enormous. This is neither a practical crossover estimate
nor a claim to the first subquartic algorithm.

## Four tables and weights

The same design works if each of four distinct classes contains $n$
vertices, and an input bit tells whether a choice from three classes is an
edge. It counts tuples choosing one vertex from each class. More generally,
for any fixed nonnegative integer $p$, replace each bit by a natural number
at most $n^p$. The algorithm returns

$$
\sum_{i,j,k,l} A_{ijk} B_{ijl} C_{ikl} D_{jkl}.
$$

The tables are contiguous, last coordinate fastest. The time exponent
does not depend on $p$, although the constant can. For ordinary counting,
copy the increasing triples from one table to each of the four tables,
putting zero elsewhere. All four factors can be nonzero only if
$i<j<k<l$. Preparation is charged.

## Why the exponent improves

A direct multiplication of two of these tables leaves indices entangled
with the other two. Instead of always pairing the same two faces, the proof
expands the sum into terms that can use **different pairings**. It then
bounds each paired computation together with the indices it must still
carry. The main steps in [SharpHyperclique.lean](SharpHyperclique.lean) are:

1. **Encode vertices.** Use the Behrend construction, as in
   [Chan et al., Lemma 2.3](https://arxiv.org/pdf/2611.06813#page=3).
   Label a vertex by $x,x+v,x+2v$ with all the vectors $v$ on one
   discrete sphere. A nonconstant three-term arithmetic progression cannot
   lie on a sphere. As a result, the labels on overlapping faces force the
   same vertex choices. The resulting contraction has six shared indices
   and preserves every multiplicity. A full six-index graph tensor is a
   different problem.
2. **Choose pairings.** A crossing identity splits each shared coordinate
   into channels with signed offsets. Reversing the pairing changes the
   **sign** of the offset in each cutoff. Choose the orientation in which
   these corrections sum to a nonpositive number, then sort positions by
   cutoff and deal them round-robin to balance the loads.
3. **Price the whole local tensor.** The spectral placement theorem gives
   three sites in a space with nonpositive curvature. The rectangular
   matrix upper bound constrains the three wire lengths. Estimate the
   remaining tensor at the third site and at a point 0.4085 of the way
   from the opposite midpoint toward that site. The two estimates together
   give 3.7305, with exact rational inequalities, not a numerical fit.
   See `HC4.three_site_bound`, `HC4.cat_bound` and `HC4.wire_copositive`.
4. **Use one finite design.** Encode possible blocks and orientations as
   selectors of a single larger tensor before taking a power. This controls
   arbitrary mixtures of blocks, not only powers of a single block.
   Allowing for the selectors and padding gives a bound on the number of
   channel words times the transform size of $O(n^{3.7308})$. The gap to
   3.731 pays for all fixed powers of the logarithm.

Only the **upper bound** for rectangular multiplication is needed.
The imported matrix convention multiplies an $i×k$ matrix by a $k×j$
matrix. The proof matches their shared, row and column indices explicitly
in `HC4.wires_coeff` and `HC4.wires_decomp`. It uses a finite tensor-rank
bound over the same field, not an identification of arbitrary arithmetic
circuits with tensor decompositions.

## Uniform algorithm and cost

[UniformHyperclique.lean](UniformHyperclique.lean) constructs the design and
proves its cost. The statement file includes the actual loops and charges
so the existential witness cannot substitute an arbitrary output function
or report its own time.

- **Initialize once.** Search finite codes in order for a rational
  coefficient table, a label and the integer parameter checks.
  `HCU.Cert.existence` and `HCU.Cert.first_ok` justify the selection.
  This phase is independent of $n$ and the input, and the theorem allows
  any fixed additive startup cost. No small explicit numerical instance
  of this certificate is asserted.
- **Pad and scatter.** In the fixed radix $a$ use $1+⌊\log_a n⌋$ digits.
  This pads to at most $an$ vertices. Reuse the same label digit by digit.
  Zero the target arrays and write each source cell at its computed address.
- **Transform.** For each channel word, materialize two forward transforms,
  multiply corresponding entries, and apply the reverse transform. Do this
  for each pair, then take the dot product after permuting the last two
  indices. Partial rows are stored once and reused. With rank $R$ and
  length $ℓ$, one transform uses at most $(10(R+1)ℓ+3)R^ℓ$ events.
- **Recover the exact answer.** With common denominator $D>0$, put
  $L=n^4(n^p)^4$. Work modulo $DL+1$, where $-L$ is an inverse of
  $D$. This works even when the modulus is composite. The least residue
  is the answer because the integer sum is between 0 and $L$.

The precise rules in [Challenge.lean](Challenge.lean) are mirrored in
[Execution.lean](Execution.lean) so the statement and the proof can be
checked independently. The program is defined in terms of `HCU.Run`. Each computation has a value
and a strict event count. A table allocates once and pays for each entry
and store. A fold pays for initialization and each summand and update.
A view permutes addresses without copying. A read accesses a materialized
cell, not a thunk. For $t$ events, $d$ channel positions, $w$ bits and a
fixed allowance $J$ for local data, the charge is

$$
\mathrm{start} + 256(J+1)(d+1)^3 \cdot 64(w+1)^2 (t+1).
$$

Add the explicit header cost and, for the ordinary problem, $1+68n^3$
preparation events at the arithmetic tariff. The last clause of the theorem
bounds the widths of the index spaces, memory, counters and modular data.
`HCU.Address` gives the mixed-radix index computations, and `HCU.Bits`
checks arithmetic and digit operations. These support the interpretation
of this **specific** program. An arbitrary pair of a value and a number
of ticks is not by itself a complexity proof.

## Arithmetic circuits

[FourHyperclique.circuit](Challenge.lean) is a separate, supporting statement.
For any field and each positive $n$, a single division-free circuit of
$O(n^{3.731})$ binary additions and multiplications computes the four-table
polynomial over every commutative algebra over that field. Its inputs are
the four tables and field constants. The circuit is chosen before the
entries and the target algebra, but can depend on $n$. This gate count
alone would not establish the uniform time bound.

## Provenance and verification

The historical fine-grained question appears in
[Lincoln, Vassilevska Williams and Williams, Hypothesis 1.4](https://arxiv.org/pdf/1712.08147#page=4).
Prior refutations include [Fischer](https://arxiv.org/abs/2611.03880) and
[Alman et al.](https://arxiv.org/abs/2611.05082). The crossing and balancing
steps build on [Khoruzhii](https://lemmata.iol.berlin/crossing-decomposition)
and [Pokutta](https://lemmata.iol.berlin/energy-shell-crossings).
[OpenAI’s Lean development](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/107.md)
supplies the spectral and matrix tools. See [NOTICE](NOTICE) for exact
sources, licensing and AI assistance.

The pre-port proof was checked with Lean 4.33.1 and replayed in a fresh
kernel environment. This project pins Lean and Mathlib **4.35.0**.
The [repository instructions](../README.md#reproduce) distinguish local
checks from verification of a specific registered snapshot.
