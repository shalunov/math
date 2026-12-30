# FirstJump.Coding.Internal

Private review copy for the integrating lead. No publication or new edition. Local source commit `6a03c5601e0c37a0af03cc303cfe56845a50ba92` contains the 16 Lean modules in this archive. The file `internal/evidence/Sources.sha256` pins them individually.

The subject is the coding argument in lines 515–574 of `martin/first-successor/2026-12-30/first-jump.tex`, read with the adjacent audit at private revision `0ab11dc04a6ae2c4e722aa258edc30776b540ee8`. SHA-256 values are `f2e2992ad7eb83af74da45774fd253f76a45e0f5ab54f626a781ac500a6c757e` for the TeX and `41fcbbca2f1b36231acd20e3b8f9902453af455b5bc75f2516c291e2714385ac` for the audit. Neither manuscript is copied here.

## Receiving interface

Use `import FirstJump.Coding.Internal` and `open FirstJump.Coding.Internal`. All naturals, reals, schedules and degrees refer to the same arbitrary `M : IU823FO.Model.{u}`. The model operations are those of the pinned monograph. The only external naturals used in the verification utility count declarations. All mathematical induction in the client uses `IU823FO.D.ind` on a definable formula or an existing internal theorem.

```lean
open IU16410 IU823FO IU821FO
open FirstJump.Coding.Internal
variable {M : Model} {H : N M → Real M → N M → Fn M}
example (h : Majorant H) : Clock (plan H) := (coding h).1
example (h : Majorant H) :
    ∃ b : Real M, ∀ x, TLe b x → ∀ R,
      IU823FO.degree (v (plan H) x R) = IU823FO.degree (join x R) :=
  (coding h).2.1
```

Read `internal/Receiver.lean` for the checked client with unbundled inputs. Exact theorem types and axiom lists are in `internal/evidence/Receiver.txt`. The required analytic input is `FirstJump.Coding.Internal.Majorant H`. Its fields have these meanings.

- `internal` requires formula definability of the grid in all parameters, using `Num`, `RV` and `FnV`.
- `box` bounds every numerator by `pow q` at the `pow q` grid points, each with weight `1 / pow q`. Values also have denominator `pow q`. Here `pow q` is the internal integer 2^q.
- `mean` is the bound 2^(-n) on the grid mean for all sufficiently large internal q at each n and vertex. A grid rounded down from a bounded martingale preserves this input. The lemma uses internal level zero too. A family starting at level one can set row zero identically zero.
- `weak` only asks for continuity of pairings with an individual fixed column `H n z`. At precision k there must be a prefix length m such that for each x agreeing with y through m bits, all sufficiently fine grids satisfy the corresponding dot product bound 2^(-k). The cutoff in q may depend on x. A strict spare bit of precision suffices to pass from converging grid pairings to this weak condition.

In formulas, `mass q = 2^(2q)` and `volume q = 2^(3q)`. The former normalizes L¹ and the latter normalizes products. `Later P` means `∃ b : N M, ∀ i, b ≤ i → P i`. This component constructs no fixed point or weak martingale. Its connection to another worker's concrete majorant family still requires a checked provider of the four fields. The estimates after the coding lemma and the overall first-jump theorem are outside this component. No extra determinacy or invariance premise is used here.

## Construction and bounds

1. `history`, `run`, `hist_look` and `stage_history` realize numeric prefix recursion with `iter`. The instruction chooses a single positive width and a table per depth. The actual state depends on the sampled past. One simultaneously chosen list works for all states, so the cursor and the schedule are independent of x, r and t.
2. `Clock` includes an internal graph, starting position 1, positive widths, exact advance, and the bounds needed for all earlier blocks. With R = join r t, the marked stream is `join (join x r) t`. The marker address in column d is `cp (draw s t d) (bit (stream x R) d)`. `marker` and the model's `codeRead` prove `degree`, with base `code s`. `join_le_v` is unconditional on x. `stage_local`, `finite_range`, `agree_limit` and `limit_local` give finite range and prefix continuity in the internal topology.
3. `uniform` lists every extension of a fixed prefix exactly once and `uniform_draw` proves distinctness of the corresponding markers. `settled` fixes the parent and current bit before sampling. `prefix_fixed` fixes arbitrary prefixes of R by all sufficiently late stages. `conditional_mass` uses a bijection on the existing A.4.3 ticket sets to compare fresh sampling with `RR.Internal.Listing.Lottery.Shift.Energy.cond`. With cursor p and width j, multiplying the fresh sum by 2^p gives the full conditional mass on any `Coins` list of width p+j. `signed_conditional` applies this to both sides of the step. The signed increment at one grid point is represented by `positive` minus `negative`, with normalizer 2^(q+j). `conditioned` takes the absolute value only after summation.
4. For each possible state, `weak_rows` derives eventual weak smallness against an internally finite sum of columns. `weak_cross` bounds the signed cross term. `polar` is the exact integer identity for the quadratic expansion. The diagonal contributes at most the grid volume. Each insertion costs at most four times that volume in squared energy. `fit_all` and `choose_list` select distinct markers by internal induction, simultaneously over all low levels and states. For p past bits the state list has 2^(2p) entries, including possible duplicates. With k = d + 2p and j = 2k + 2, `power_l1` gives per-state tolerance 2^(-k). `high_level` uses the mean bound when n ≥ k + 1.
5. `drift H d n q` sums all absolute conditional grid errors over this finite state list. `conditioned_le` majorizes every realized conditional error by that sum. `drift_bound` gives the uniform normalized bound 2^(-d), eventually in q for every internal d,n. `summable` gives the geometric tail bound 2 / 2^p for every internal interval [p,m). The integer tail uses a common denominator `stretch (mass q) (pos (plan H) m)`. This is an estimate on arbitrary internal finite sums in the grid limit.

## Reproduction

Use Lean 4.35.0 from the official Linux release and the public repository `shalunov/math` at `770747973d3b438194ff8a0ca5c55c2ee43d281f`. The A.4.3 path is `invariants-and-universality/lean/preserved-codex/a43-relative-randomness`. The project Mathlib pin is `56a005855ea17e0b0958f73ec801ae140b0a1679`, but the arbitrary-model package uses no Mathlib module. The archive includes no third-party object files. The 285 public source hashes are in `internal/evidence/Providers.sha256`.

From the root of the archive, set `FIRSTJUMP_BOOK` to the absolute path of the pinned repository. With existing A.4.3 objects in its build folder, run `bash internal/replay.sh all`. An alternate object folder can be supplied as `FIRSTJUMP_PROVIDERS`. To build directly from the public Lean files with no prebuilt providers, use `bash internal/replay.sh cold`. The cold option is a convenience script. The recorded run used the stock and RR object files built with the original A.4.3 compiler flags. The new source rebuild runs in a fresh directory, checks byte-for-byte object and receiver hashes, runs the named Lean checker and repeats the empty-environment replay.

`internal/Atlas.lean` adapts the public KernelAtlas utility. It traverses the proof and type dependencies of every local theorem plus the named roots, refuses unsafe or partial constants and any extra axioms, then replays the whole closure in an empty kernel environment and compares all types. The recorded replay covers 1,785 declarations including 324 local declarations. The closure has only `propext`, `Classical.choice`, and `Quot.sound`. Inspect `internal/evidence/Named.txt`, `Kernel.txt`, and `terms.tsv` for the results and direct local dependencies.
