# FirstJump.Coding

Private review copy for the first-jump integration. The entry point is `import FirstJump.Coding`. The source checkpoint is local Git commit `a16e471c8d41809ce0478bb6e30b69459c77906c`. The separate receiving client in `FirstJump/Coding/Client.lean` checks the concrete input conditions and the signed scalar drift formula.

## Scope and conventions

This package proves the coding schedule in lines 515–574 of `martin/first-successor/2026-12-30/first-jump.tex` for ordinary monograph tapes. It uses the majorant bounds at positive levels as inputs. It does not construct the majorants, perform the subsequent separation estimates or interpret the argument over the nonstandard naturals and reals of `IU823FO.Model`. No full Martin II result follows from the package alone.

The proof and audit were read at private commit `0ab11dc04a6ae2c4e722aa258edc30776b540ee8`. SHA-256 values are `f2e2992ad7eb83af74da45774fd253f76a45e0f5ab54f626a781ac500a6c757e` for the TeX file and `41fcbbca2f1b36231acd20e3b8f9902453af455b5bc75f2516c291e2714385ac` for `first-jump-audit.md`. The archive contains the new Lean code and verification material only.

All code below is in namespace `FirstJump.Coding`. The underlying type `RawBudgetGame.Tape` abbreviates `JPCube.Cantor`. We use `MissingMass.join` and `MissingMass.split` with the left coordinate at the even addresses, `JPCube.fairHaar`, and `DegreeObstructions.ActualTuringLe` and `actualDegree`.

* `Field` abbreviates `ℕ → Tape → Lp ℝ 2 (fairHaar.prod fairHaar)`. The three fields in `Bounds H` are weak continuity against every real Hilbert vector, almost-everywhere membership in [0,1] at each input and integral at most `(1/2:ℝ)^n`. All use `1 ≤ n`.
* `coding (h : Bounds H)` supplies a schedule and a single cone base. For direct use, `obtain ⟨S, good⟩ := schedule_exists h` and `obtain ⟨b, deg⟩ := degree S`. Exact expanded types and the axiom list are in `evidence/Client.txt`.
* `vd S d x R` and `v S x R` have theorems `continuous_vd`, `finite_vd`, `continuous_v` and `tendsto_vd`. The degree equation is `actualDegree (v S x R) = actualDegree (join (x,R))` whenever `ActualTuringLe b x`. The reverse reduction `join_le_v` holds everywhere. The upper reduction searches a single prefix table encoding the continuous operator.
* At each depth we choose the same width and distinct list for every state, by simultaneous selection over the entire finite set. This is a special case of choosing lengths from the earlier history. The state records the parent and the next bit. The position is common at that depth, starts at 1 and advances by the positive block width. The finite set `states S d` may include unused states, so the sum estimate also holds on the reachable subset.
* The exponential tail follows from the stronger squared norm estimate on differences, `Bounds.diff_sq`. The finite part uses weak convergence. Pairwise inner products bounded by `1/N` for `N = 2^j` yield squared average norm at most `2/N`. The selection is independent of the input tapes. Each layer allows per-state tolerance `2^(-d)/(card + 1)`.
* `Reads m W` means that agreement below m determines W. Use `current_reads`, `prefix_reads`, `uniform` and `conditioned` with fixed x and coefficient r. Translation flips only the fresh block, leaving the earlier prefix fixed and preserving fair measure. `conditioned_le` discards indicators after averaging signed increments. `Good.changeAt_le` sums the absolute integrals of these signed scalar averages. `Good.drift_le` and `Good.summable` use the corresponding Hilbert elements. `delta_ae` and `changeAt_ae` relate their representatives almost everywhere.

## Reproduction

The public monograph checkout is `shalunov/math` at `770747973d3b438194ff8a0ca5c55c2ee43d281f`. Its A.4.3 directory is `invariants-and-universality/lean/preserved-codex/a43-relative-randomness`. The stock hashes in its `stock.tsv` originate from provider revision `8460a860bba650934c176d30c69b5152e1217967` and match the files in the public checkout. The direct monograph imports are `JPCube`, `PrintedRawMissingFairSplit841` and `IUYuFiniteArithmetic`. Only the 78 stock modules in this closure are required. Lean is 4.35.0 Linux x86-64, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

For an existing A.4.3 build, set `FIRSTJUMP_DEPS` to the directory containing `lean/bin` and `mathlib/.lake`, and `FIRSTJUMP_RR` to the A.4.3 directory containing `build`. Alternatively, on a clean Linux machine, `./bootstrap.sh` is the optional cold download recipe for public dependencies. It assumes Git, curl, tar, zstd, Python 3, GNU make and the normal Lean cache prerequisites. It is assembled from the individual acquisition steps used here and was syntax-checked separately.

```sh
sha256sum --quiet -c SHA256SUMS
./replay.sh all
```

The replay checks all 78 stock objects and 132 pinned companion files, compiles ten local modules with warnings treated as errors in a fresh directory, compares the receiving client and object hashes, then runs named replay and a transitive kernel replay. One can also run `./replay.sh build` and then `./replay.sh kernel`. To use the resulting objects, prepend the path in `logs/build-path` to the monograph's Lean search path.

`CodingAtlas.lean` adapts the published A.4.3 verification tool to these modules. It loads the separate client, traverses the types and bodies of all local theorems and their dependencies, checks the axiom set, rejects unsafe and partial dependencies and replays the closure in an empty Lean kernel environment. It compares every declaration type and checks the named roots. The 31,325 declarations include 199 local declarations. The receipt in `evidence/Kernel.txt` and the named replay in `evidence/Named.txt` use Lean's own kernel in separate processes. They do not claim a second implementation or a replay of unrelated Mathlib declarations.
