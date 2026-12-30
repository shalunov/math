# Internal weak majorants for FirstJump

Private checkpoint for integration and review. The source tree is disjoint from the concrete Mathlib proof. Nothing in this archive changes the monograph or publishes a new edition.

The private reference is lines 371–434 of `martin/first-successor/2026-12-30/first-jump.tex` and the adjacent audit at `original manuscript checkpoint` revision `0ab11dc04a6ae2c4e722aa258edc30776b540ee8`. The two SHA-256 digests are `f2e2992ad7eb83af74da45774fd253f76a45e0f5ab54f626a781ac500a6c757e` and `41fcbbca2f1b36231acd20e3b8f9902453af455b5bc75f2516c291e2714385ac`. The manuscripts were read separately.

## Entry points

Use `import FirstJump.Majorants.Internal` and `open FirstJump.Majorants.Internal`. The model `M : IU823FO.Model.{u}` is arbitrary. Natural numbers, witnesses, partition sizes, dyadic precisions and all tapes live in that model. The determinacy hypothesis is the monograph's `AD M`. It supplies the null cover and convergence in measure. No additional DC instance is required here. There is no degree map or invariance hypothesis in this analytic argument.

```lean
theorem major_open (ad : AD M) (e : Inside lev) (t : OpenTrim E lev) :
    (∃ L, Presents L E lev) ∧ IsClosed (Family E lev) ∧
    (∀ b, ∃ g, Family E lev b g) ∧ (∀ b g, Family E lev b g → Conclusion E lev b g)
```

`major` takes the equivalent finite cap `Trim E lev`. The two statements are related by `trim_iff`. The family is represented by an object of M via separation on joined tapes. Membership on canonical charts is the equivalence in `Presents`. The proof `familyD` also supplies formula definability with parameters. Closedness is in the product of the prefix topology on `b` and the positive strict-comparison topology on the cube. The definition `IsClosed` quantifies over all valid bracket names, including different names for the same point.

## Event and coordinate conventions

* `E : Real M` is the marked tape of joint open rectangles. The level function `lev : Fn M` is an internal function, with `lev h = n` for a row coding (j,C,n). All rows use the same cube.
* Set a mark at `cp h w` for a rectangle whose word is `w = cp baseWord (cp tests (cp pairWord seedWord))`. These are the monograph cylinder codes and its finite list of positive chart tests. `Live` checks the mark, the base cylinder and `Consumer.Shows`. `Hit` checks the pair and seed cylinders. `Event E b (Chart.record g) h x s` asserts existence of a live witness hitting `x = join m u` and `s`. Here `s` is the fair tail after conditioning on the prescribed cylinder C. The row includes C.
* `Trial` restricts witnesses to `w < q` and pair and seed word lengths at most half the stage q. It examines `join x s`. The finite predicate on the seed alone is `Fiber`. Their union gives the full event by `event_iff`.
* `OpenTrim` requires the original cap `Thin (fun u => Event E b (Chart.record g) h (join m u) s) (lev h)` for every b, valid cube name g, row h, tape m and seed s. `Trim` asks for the corresponding size inequality on each finite trial. This is where the shifted simulation and sequential clipping proof enter. Neither the joint mass estimate nor a fixed point is an input.
* The coordinate for row h and the d-bit prefix of x is `slot h x d = cp h (Cyl x d)`. Its closed dyadic interval at precision p is `g (cp (slot h x d) p)`, decoded by `lo` and `hi`. `Lower`, `Upper` and `SumLe` are cross-multiplied comparisons at every precision.

## Construction

Two finite product counts give `budget_of_trim`. The operator `operator E b` computes the finite conditional masses on the rational charts in the internal cubical construction. `RR.Internal.Cubical.cube_fixed_point` applies to its proved internal graph and box bound. `lower_block` preserves all strict readings used in an earlier trial. The common barycentric template then preserves the affine child identities, the root budget and every lower constraint. This proves `section_nonempty` at each b. Finite chart readings and finite base prefixes also prove `family_closed`.

The bounded martingale argument uses a finite trading estimate and internal upcrossings. One `Small` code covers all rows and all thresholds simultaneously. The representative `limit g x` is the dyadic limsup chart. Its graph is a model field, it belongs to the cube on every tape and it dominates every finite seed probability even on the exceptional set. Almost everywhere the prefix means converge to it. The same clopen approximants are Cauchy in the internal squared norm by `L2.strong_cauchy`. The root bound is the L¹ bound because the representatives are nonnegative and `L2.conditional_means` includes the root.

Weak continuity uses the dyadic completion. A test is a difference of two internal Cauchy sequences of nonnegative dyadic cylinder functions. `L2.WeakAt` quantifies over all these names. It compares pairings at independent test indices and independent martingale levels on arbitrary common refinements. The proof projects to a fixed clopen test and bounds the two errors by the uniform norm estimate. This is a statement about the internal completion through its names. No identification of a possibly nonstandard model's completion with an external Mathlib Lp space is used.

`Above E b Z h x a q` expresses the strict lower cut Bₕ(b,p;x) > a / 2^q as a finite witness. Its definability is `aboveD`. The joint lower semicontinuity theorem `above_open` uses one internal prefix length for b, positive chart readings and x. The exact equivalence `above_thin` identifies failure of the strict comparison at 1 / 2^q with the monograph's seed bound `Thin`. The fields `Conclusion.strict` and `Conclusion.fixed` respectively transfer strict comparisons to the limit chart and bound the open event on the joint (u,s) tape at every fixed m. The latter is the product-measure form of the integral bound for Bₕ.

## Coding interface

Use `import FirstJump.Majorants.InternalCoding`. The theorem `FirstJump.Majorants.Internal.L2.grid_majorant` has the following type in the namespace `FirstJump.Majorants.Internal.L2`.

```lean
theorem grid_majorant (ad : AD M) (gdef : Graph G) (cont : Continuous G)
    (r : Inside row) (idx : ∀ n, lev (row n) = n)
    (s : ∀ x, Family E lev (b₀ x) (G x)) :
    FirstJump.Coding.Internal.Majorant (grid G row)
```

Here G assigns bracket tables to paths. `Graph G` means that definable real inputs yield definable function values via `RV` and `FnV` in every context. `Continuous G` requires finite positive chart readings at y to persist on a prefix neighborhood of y. The level-preserving function row freezes the choices of j and C. The input s is membership of this selection in the constructed closed family. Selection from the required cofinal subcollection is a separate step in the manuscript.

The integer `grid G row n x q i` is the lower endpoint at precision q of the mean on the depth q cylinder sampled by Coding's `word q i` in row `row n`. The four fields of the original Coding structure are proved. In particular `L2.exact_root` gives the mean inequality at every q by eliminating the rounding error at arbitrarily high auxiliary precision. `L2.grid_pair` proves Coding's fixed-column estimate on its simultaneous depth and precision grid. `L2.coding_clock` applies the imported provider. `Receiver.lean` is a checked client, including the cone degree conclusion from that very provider.

This package proves the internal weak-majorant construction for the indicated model-coded event and implements its Coding interface. Further integration must supply the event tape and its trim cap, and the continuous cofinal selection and row function. It makes no assertion of the full arbitrary-map Martin II theorem.

## Pins and replay

| Dependency | Pin |
| --- | --- |
| Lean Linux x86-64 | 4.35.0 release, `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Monograph | `shalunov/math` revision `770747973d3b438194ff8a0ca5c55c2ee43d281f` |
| Public imports | A.4.3 `RR.ModelChartReader` and `RR.ModelCubePayoff`, with 344 files in the checked public closure |
| Internal Coding | private checkpoint `108b0083e48db13a449b75446bc6b75b9d734004`, 53,120 bytes, SHA-256 `f5f74ef56763d6cfe0cbdf2bad5412ea07af8c030718af9ec8ea3bedc5f750e3` |
| Internal Coding Library file | the archived source package |
| Local source commit | `5f9440822c77e07688a01e2f2141ffb6636cb437` |

The concrete package separately uses the prescribed Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. This internal closure uses Lean and the actual A.4.3 model modules without a Mathlib import. The Coding dependency is retrieved separately by authorized Library access. No private dependency is redistributed here.

Run in a clean unpacked copy using Bash, Python 3 with tar data filtering, GNU Make and coreutils. Put the pinned Lean release bin directory first on PATH, including leanexport, leanchecker, lean4lean and nanoda_bin. `FIRSTJUMP_BOOK` is the root of the pinned monograph checkout.

```bash
export FIRSTJUMP_BOOK=/absolute/path/to/math
export FJM_CODING_ARCHIVE=/absolute/path/to/FirstJump-Coding-Internal-private-108b0083.tar.gz
bash replay.sh cold
```

The cold command uses the pinned public stock map and strict build rules in an isolated build tree. With matching A.4.3 objects already available use the following instead.

```bash
export FIRSTJUMP_PROVIDERS=/absolute/path/to/a43-relative-randomness/build
bash replay.sh all
```

`bash replay.sh core` compiles the 21 analytic modules with existing public providers and needs no Coding archive. `bash replay.sh build` also compiles the two adapters and the receiver. The full replay checks the archive digest, all 16 Coding sources, the Coding receiver and object hashes, then compiles the local modules with warnings treated as errors. The independent steps can be repeated with `bash replay.sh signatures`, `named`, `independent` or `fresh` after a build. For a later invocation after cold compilation set `FIRSTJUMP_PROVIDERS="$PWD/build/cold/build"`.

The files `evidence/Signatures.txt` and `evidence/Receiver.txt` give the actual declarations and checked interfaces. `Named.txt` records kernel replay of the 23 owned modules. `Fresh.txt` records a separate fresh-kernel replay from the top import. The 35 theorem roots in `targets` include Coding's own theorem. Their common proof export is checked for all root names, proof references and precisely the stock axioms propext, Classical.choice and Quot.sound. The checker `leanchecker --from-export`, Nanoda and Lean4Lean check that export. Lean4Lean reports 2,684 declarations. `Roots.tsv` identifies the actual name, type and term expression IDs. `Terms.sha256` pins the regenerated export. The checker binaries, sources and object receipts are pinned separately. Raw .olean files and the large export are regenerated by the scripts.
