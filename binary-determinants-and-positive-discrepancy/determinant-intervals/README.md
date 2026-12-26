# Theorem 1.3 · Binary determinants and prescribed inverse entries

[The pinned interval theorem](https://github.com/shalunov/math/blob/bf178f38ab6d8f719899a89f471b118d1179dd30/binary-determinants-and-positive-discrepancy/binary-determinants-and-positive-discrepancy.tex#L139-L148) is proved as `BinaryRange.theorem1_3` in **BinaryRange.lean**. The file imports only Mathlib. It contains every preparatory result used in the proof. The construction takes **C = 30** for each real A > 0, with a threshold N that may depend on A.

## Statement crosswalk

The TeX revision is `bf178f38ab6d8f719899a89f471b118d1179dd30`. The source blob is `17bbefff0f0fb272e7ab42768e0926770e624a0b`. Line references below point to this [TeX file](https://github.com/shalunov/math/blob/bf178f38ab6d8f719899a89f471b118d1179dd30/binary-determinants-and-positive-discrepancy/binary-determinants-and-positive-discrepancy.tex) and to the supplied Lean source.

| TeX lines | Mathematical requirement | Lean lines in BinaryRange.lean |
|---|---|---|
| 93, 145–147 | Binary square matrices of order n | 1260–1263. The index type is `Fin n` twice, the entries are integers and each entry is 0 or 1. |
| 96–97, 117, 142–144 | Natural logarithm, Φ(n) = (n/2) log(n/4), real exponent A and an inclusive bound on the magnitude of k | 1412–1413. The formula uses `Real.exp`, `Real.log`, and real exponentiation. |
| 140–144 | Every real A > 0 admits one C > 0 and one eventual threshold, common to both conclusions and all k | 1409–1416. Lines 1417–1423 obtain the witnesses from `eventual_bounds` and apply `finite_range`. |
| 145–147 | A determinant equal to signed k | 1414. The value of `B.det` is k itself, including negative k and zero. |
| 145–147 | A specified inverse entry of a separate unimodular binary matrix | 1415–1416. Both positions are universally quantified before the existential U. The determinant of U is 1 or −1. Its integer inverse has value k there. |

**Check.lean** lines 10–19 give the exact statement with both matrix types and the binary predicate expanded. Lean accepts the original proof term directly with `Real.rpow (Real.log (n : ℝ)) A` in the denominator. Lines 22–40 also prove the full statement with an explicit integer witness V, proving both UV = I and VU = I for V = U⁻¹. The determinant condition makes this the ordinary inverse of a unimodular matrix.

## How the proof works

1. **Choose the dimensions** (lines 41–598). Symmetric Paley matrices over fields of size 3^(2r+1) and tensor products supply suitable Hadamard orders. For aᵣ = 3^(2r+1) + 1, replacing aᵣ₊₁² by aᵣaᵣ₊₂ increases the logarithm by a quantity between 1/(6·9ʳ) and 3/(9^(r+1)). Twenty choices per scale suffice to approximate a required logarithm. This gives a power of two q and an even Hadamard order b with n − 2qb between n/log^(A+2)(n) and ten times this value. This elementary order selection avoids a prime distribution assumption.
2. **Produce m signed powers** (lines 600–890). Put m = qb and 2R = m − b + 2. The tensor G of a doubled conference matrix and a symmetric Hadamard matrix has square −(q−1)bI and holes on whole b by b diagonal blocks. The shifted unit bidiagonal system D has solution yⱼ = (−R)ʲ for 0 ≤ j < m and a binary right-hand side. Encode x = (G + I)y in a doubled system. The correction needed to recover D is constant across interior rows of each block. One additional correction handles each block end.
3. **Implement the corrections and read k** (lines 892–1245). A unit triangular binary system computes signed linear forms with three auxiliary blocks per bit. It preserves the determinant of the corrected system. Signed digits then express every integer with |k| < Rᵐ as a linear form in the designated coordinates.
4. **Realize both matrices** (lines 1247–1405). Pad by an identity block and apply two unit borders to obtain the desired inverse entry. Independent row and column permutations put it at any prescribed position. Cramer's rule gives a determinant witness by replacing one column, and a row swap fixes its sign when needed.
5. **Close the interval** (lines 1407–1423). The dimension budget is 2m + (4d+1)·2q + 4d + 4 ≤ n with 4m + 4 < 2ᵈ. The proved exponential upper bound is strictly less than Rᵐ. This strict inequality covers the closed interval of the theorem.

## Reproduction

Use the Lean 4.35.0 toolchain specified in `lean-toolchain` and the Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. With Lean managed by elan, run the following in the extracted project.

```sh
lake exe cache get
lake build BinaryRange
./verify.sh
bash replay.sh
```

Use `./verify.sh` for verification. It compiles `Check.lean` directly with `lake env lean`. There is no `Check` Lake target.

The two Lean files are the entire new proof and audit source. The build uses the supplied Lake configuration and lockfile. `verify.sh` checks both files against an empty source baseline, verifies the revision and clean Mathlib checkout, runs stock Lean with trust level zero, prints the statements and axiom sets, and replays both project modules with stock `leanchecker`. The expected status 1 from `git diff --no-index --check` records an added file. Its diagnostic output must be empty.

The separate `replay.sh` exports the three theorem declarations and their transitive dependencies using stock `leanexport`. It feeds that export to the default kernel using `leanchecker --from-export`. The export is a large intermediate file regenerated in `.lake`. The project requires only the pinned toolchain and Mathlib with its listed dependencies for the proof.

The logs in **records/** are from the supplied source. Each reported theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. The archive omits dependency checkouts and generated build products.
