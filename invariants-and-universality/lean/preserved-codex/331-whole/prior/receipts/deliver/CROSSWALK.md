# Universal colors · §3.3.1 · ce:thm:palette

**Verified result.** In `InvariantsUniversality.Palette`, `realizable_iff` characterizes the actual families realized on the source space X. The raw column range and the closed shape both equal the prescribed family. Each nonempty member has a countably infinite fiber. `unordered_surjective` gives all orbits on actual n-element subsets of X. `palette_card` proves all eight printed palette sizes.

**Source.** Public [shalunov/math at main as read](https://github.com/shalunov/math/blob/b709683c1a6ce69507a056f21c8aaef7acc2b0cc/invariants-and-universality/Source/Canonical-Equivalences.tex#L380-L420), commit `b709683c1a6ce69507a056f21c8aaef7acc2b0cc`, file `invariants-and-universality/Source/Canonical-Equivalences.tex`, Git blob `1d028a0c2a0ed9245c28009f3adf898ee71ba9a0`. The [counts and pairs](https://github.com/shalunov/math/blob/b709683c1a6ce69507a056f21c8aaef7acc2b0cc/invariants-and-universality/Source/Canonical-Equivalences.tex#L434-L438) are in the same blob.

## Printed lines and Lean declarations

Line numbers on the right refer to the single new source `IUUniversalPalette.lean`. Exact types printed by Lean are in `signature.txt`.

| TeX lines | Lean lines | Scope and correspondence |
| --- | --- | --- |
| 15, 47–52 | 27–31, 42–49 | `C` is ℕ → Bool. `X` consists of actual countable infinite sets of such reals. `Tuple n` is an embedding of Fin n into X, with position i corresponding to printed i+1. `col` is point membership. `shape` adjoins ∅ and takes intersections indexed by arbitrary sets of reals, including the empty intersection. |
| 380–388 | — | Host and copy context only. The construction takes no host, layer, reduction or regularity hypothesis. |
| 390–394, through “positions” | 31–74, 138–165 | `Good` asserts both endpoints, binary intersection closure, and injectivity of membership profiles. `Color n` is the subtype of these families. `shape_good` proves necessity. `Good.contains_shape` reduces arbitrary intersections to finitely many distinct columns. `color_surjective` and `realizable_iff` give the source result. |
| 394–396, through “arity” | — | Every-copy inevitability and simultaneous factorization are outside this result. |
| 396–397, 418–419 | 169–258 | `tupleAction` precomposes with the inverse permutation. `col_smul` sends each column to its image. `colorAction`, `shape_smul` and `color_smul` implement the same relabeling on shapes. `Orbit` is the actual action quotient. `range_eq_iff` identifies enumerations, and `unordered_ofFinEmb`, `unordered_eq_iff`, `unordered_surjective` descend to n-element subsets of X. |
| 400–407 | 146–153 | The unary source shape is the full power set, consistent with lines 403–404. No first-layer or Borel test is asserted. |
| 409–417, through “answers” | — | No unary alternative, first injective layer, or equality for an arbitrary pulled-back list h is assumed or proved. |
| 417–418, “Each shape occurs” | 76–165 | `tag` injects column–integer pairs into C as single-bit sequences. `block_infinite` and `block_disjoint` give the streams. `rows` uses only blocks whose columns contain the position. The full column guarantees infinity, and separation gives injectivity in `realize`. `occurrences`, `fiber_eq_block`, and `shape_realize` give exactness. |
| 419–420 | — | The fifteen-rule transfer is excluded. |
| 434–437, through “separation” | 319–654 | `candidate_card` proves the endpoint-only count for n > 0. `Count.card_ordered` and `Count.card_orbit` identify the computations with the actual two cardinalities. `palette_card` evaluates them by kernel reduction. |
| 437–438 | 260–311 | `pair_shape_eq` records both directed inclusions. `pair_unordered_eq` detects comparability versus incomparability of the two source sets. Transfer to first differing host layers remains separate. |

**Boundary cases.** The infinite block indexed by ∅ contributes to no row. Unused points also have column ∅. The fiber equality with a single block is restricted to nonempty columns. For n = 0, the tuple is empty, the endpoints coincide and the sole family is {∅}. For n = 1, the endpoints exhaust the power set. `shape_small` covers both, and `palette_card_zero` (lines 656–659) is separate from the printed range.

| n | Endpoint candidates | Ordered families | Permutation orbits |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 |
| 2 | 4 | 3 | 2 |
| 3 | 64 | 35 | 10 |
| 4 | 16384 | 2039 | 138 |

The proof packs truth tables in natural numbers. It considers all family words and enforces the two endpoints by a mask, leaving exactly the candidates counted in line 435. `Count.decode` is an equivalence with actual families. `bit_ordered` tests precisely `Good`. `bits_pre` and `bit_smul` implement preimage under a permutation. `bit_least` tests minimality over all coordinate permutations and `card_min` counts one least code in each fiber of the quotient map. No external enumeration or computational axiom enters the proof.

**Remaining boundary for the full theorem.** For a given arbitrary host copy, one would still need to establish that the layer readout on an appropriate subcopy transfers the source shapes. In particular lines 409–417 require a first injective layer with all earlier layers fixed, coding it and relating the output columns to closed shapes. There is no such premise in this module. Neither §3.1.1 nor §3.2.1 is invoked.

## Checking the result

Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The source imports only public Mathlib modules. Its `C` unfolds to the same type as [marked/JPCube.lean, line 17](https://github.com/shalunov/math/blob/b709683c1a6ce69507a056f21c8aaef7acc2b0cc/invariants-and-universality/lean/marked/JPCube.lean#L17), blob `568cd3e3073cb8e87c760dc58690488dddd34773`. The two files hashed as CE.tex and JPCube.txt in the receipt are local copies for pinning. No book module was imported, built or replayed.

With the pinned toolchain on PATH and MATHLIB pointing at the pinned checkout with its public dependency cache, run in the extracted directory.

```bash
export LEAN_PATH="$PWD:$(cd "$MATHLIB" && lake env printenv LEAN_PATH)"
lean -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Ddebug.skipKernelTC=false -o IUUniversalPalette.olean IUUniversalPalette.lean
leanchecker -v IUUniversalPalette
leanchecker-paranoid -v IUUniversalPalette
leanchecker --fresh -v IUUniversalPalette
{ echo 'import IUUniversalPalette'
  awk -F"'" '/^\047InvariantsUniversality[.]Palette[.]/{print "#print axioms " $2}' axioms.txt
} | lean -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Ddebug.skipKernelTC=false --stdin
```

`compiler.txt` records pins, source digest and the compiler invocation. `kernel.txt` records the replays. `axioms.txt` gives the audit for all 86 explicitly named declarations. Their combined axiom set is `propext`, `Classical.choice`, and `Quot.sound`. Only the Lean source, this crosswalk and text receipts are included.
