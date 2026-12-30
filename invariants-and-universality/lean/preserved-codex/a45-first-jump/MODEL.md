# Recovery in the monograph model

Use `import FirstJump.ReadbackInternal`, with `M : IU823FO.Model.{u}`. The input reals and natural numbers are `IU823FO.Real M` and `IU823FO.N M`. The proof uses the model's finite tables, words, charges, indices and computations throughout. It treats the model’s given degree map via `RR.Internal.DegreeMap`. The final entry point is [FirstJump.Internal.first_jump](FirstJump/ADMain.lean). It proves the four conditions equivalent. The [degree graph client](FirstJump/ADClient.lean) uses the internal graph at each degree directly. The external Borel theorem is proved separately.

## What is checked

* [ReadbackInternal.readback](FirstJump/ReadbackInternal.lean) combines attainment, the program chosen on a positive-measure core, density, observation bounds and effective recovery. It supplies a base B *before* x, and the random least z with its tree L computable in x. For the data described below it proves that the singleton {z} is effectively closed in x joined with f and that z is computable in f. The input x is assumed computable in f. The inner rows are used only on attaining tapes. The representative predicate P still has a witness at every input.
* [MinimumReceiver](FirstJump/MinimumReceiver.lean) converts L to a computably closed presentation, checks the lexicographic order and applies the verified `Minima.Internal.RandomMinimum.jump_le` and van Lambalgen theorems. Its `forward` proves the three forward implications in InternalSpec with the dyadic name. The provider's `ad_forward` also proves the three implications for the general nonnegative rational name, using `Minima.Internal.RationalLeftCE`. [Transfer.Compatibility](providers/FirstJump-Transfer-Compatibility/) proves equivalence of the dyadic and increasing nonnegative rational names, including the case of terminating expansions. [ExactNames](FirstJump/ExactNames.lean) permits signed rational approximants and includes strict lower tests at each negative dyadic tending to zero.
* [CodingReceiver](FirstJump/CodingReceiver.lean) proves the input coding and compact projection properties. [ModelRecovery](FirstJump/ModelRecovery.lean) applies the actual model schedule and derives a single cone, with the base fixed before x. The target event is evaluated at the transform of the candidate on every tape. Its identification with the selected minimum is needed only at an attaining tape.
* [ScalarGraphReceiver](FirstJump/ScalarGraphReceiver.lean) and [ScalarContinuityReceiver](FirstJump/ScalarContinuityReceiver.lean) establish the compact order, random preimage, uniqueness, definability and almost-everywhere continuity for `Scalar.Internal.transform`. [EstimateReceiver](FirstJump/EstimateReceiver.lean) uses non-dyadicity of the true point and separation on the strip to discharge the scalar prerequisites.
* [PackedInternal](FirstJump/PackedInternal.lean) and [SimulationInternal](FirstJump/SimulationInternal.lean) enumerate the observed event using converged finite binary answers. The four tapes are represented by `join (join (join r t) s) u`. The input of the observed program is `join f (join r t)` and the input of the first row is the resulting tape joined with s.
* [JointInternal](FirstJump/JointInternal.lean) proves two-cylinder density including a conull restriction on continuity, with no uniform choice of inner codes. [HitInternal](FirstJump/HitInternal.lean) obtains a matching table after the level has been fixed. It gives a strict normalized charge above 15/16. [BoundInternal](FirstJump/BoundInternal.lean) proves the upper comparison from the actual thin differences on each successful inner tape and a cover of the comparison event. The dyadic error 10/512 is strictly below 2/100.
* [SlackInternal](FirstJump/SlackInternal.lean) and [TrialsInternal](FirstJump/TrialsInternal.lean) keep the exact 1/10 slack. For every level n, selector q and dyadics a/2^h and r/2^e with a/2^h + 1/10 ≤ r/2^e, a positive observation above the latter excludes the open sublevel below the former. The test is uniform in all these model indices. The complement is enumerated in x joined with f. The lower estimate at z keeps z in the set. The uniform upper bound at each opponent excludes it using a single table chosen after the level. The singleton computation is [SingletonInternal.compute_open](FirstJump/SingletonInternal.lean) in the RecoveryInternal namespace.

## From the tests to one selected family

[ModelStatement](FirstJump/ModelStatement.lean) proves equivalence with the [independently expanded statement](providers/FirstJump-StatementAudit/) using only ordinary invariance and degree-valuedness of the graph in M. The equivalent signed clause quantifies over every local representative after choosing the input and the random. In [TransferReceiver](FirstJump/TransferReceiver.lean), each null exception is an actual model set. The two indices are fixed for all internal levels at that point. The first test contains the random. No membership in the second test is used.

[ShiftedFacts](FirstJump/ShiftedFacts.lean) obtains the adjoining identity off a coded null set by the Shifted theorem, codes the open exceptions at all precisions and supplies the closed section, least point and predicate for Condition P. For each selected input there exists a representative satisfying the predicate. The proof never asks for a function choosing representatives. [ObservedProgram](FirstJump/ObservedProgram.lean) compiles a single program index before the oracle is given and proves agreement with the positive certificates on every tape. [CylinderReceiver](FirstJump/CylinderReceiver.lean) saturates the bad set by the exterior of the inner cylinder and proves equality of each finite count inside the cylinder. The successful tape is the full seed.

[ShiftedReceiver](FirstJump/ShiftedReceiver.lean) combines these proofs with the exact producer events. The open test at index n is the written level n+1. The corresponding grid row is S n. The coding plan still uses the original grid. For a selected field at x the parameter of the local test and the transformed value agree only where required by the recovery. The [Majorants adapter](providers/FirstJump-Majorants-Receiver/) identifies the finite trials and the limiting seed cap at these indices.

## Quantitative input

The last argument to the recovery is one `G : RecoveryInternal.Cuts M` for this family, satisfying `Defined G`, `OpenCuts G`, `Lower G (grid (tables C) (chartRow d)) (selected_event β C d) (sample (hi d)) (lo (hi d))`, `Exterior G` and `Separation G`. The key is `cp (cp ell p) (cp (cp n q) (cp a h))`, with p an actual outer cylinder word. [CompactInternal.Covers](FirstJump/CompactInternal.lean) requires an open cover with normalized charge at most a/2^h only when the cut holds at z. [EstimateReceiver.Separation](FirstJump/EstimateReceiver.lean) requires a single level n for each separated pair on the strip, valid for all matching tables of arbitrary input and output lengths. The exterior predicate excludes other competitors. [EstimateReceiver.to_cuts](FirstJump/EstimateReceiver.lean) handles the ambiguity of expansions by the non-dyadicity of the true point.

[EstimatesInternal](providers/FirstJump-Internal-Estimates/) provides these requirements in `FirstJump.Internal.Estimates.for_receiver ad sel` with only AD and the actual selection. The open keys are specialized to the 1/4 threshold. See [the comparison](RECOVERY.md) for the separation argument and the specialization. [ADMain](FirstJump/ADMain.lean) uses this result with [ShiftedReceiver.from_tests](FirstJump/ShiftedReceiver.lean) and completes the reverse implication. [ADClient.two_tests](FirstJump/ADClient.lean) checks the signed test at every representative, separately from [ADClient.theorem1](FirstJump/ADClient.lean), which uses the expanded rational version.

## Replay

The original producer archive hashes are preserved as historical transport evidence in [model-archive-provenance.sha256](model-archive-provenance.sha256). The public build uses the unpacked, manifest-listed [provider sources](providers/) and does not require the original archives. See [the pinned toolchain and dependencies](ABI.md) and the [ordinary build instructions](README.md). The model-checking and export scripts also require the commands `leanchecker`, `leanexport`, `nanoda_bin`, and `lean4lean` on PATH in compatible versions; these are prerequisites for the corresponding replay and independent export checks. After the ordinary build, run

```bash
bash verify_model.sh
bash build_model_providers.sh
bash build_model_scalar.sh
bash verify_receivers.sh
bash build_model_transfer_majorants.sh
bash build_model_shifted.sh
bash build_model_compatibility.sh
bash build_model_majorants_adapter.sh
bash verify_selection.sh
bash build_model_audit.sh
bash verify_comparison.sh
bash build_model_prescribed.sh
bash verify_supplement.sh
bash build_model_estimates.sh
bash verify_ad.sh
```

The [readback replay](model-receipts/readback/Independent.txt) checked 14 roots with 2,244 declarations. The [combined replay](model-receipts/receiver/Independent.txt) checked 24 roots with 6,291 declarations. Both exports were accepted by Lean, Nanoda and Lean4Lean, with only propext, Classical.choice and Quot.sound.

[SelectionChecks.txt](model-receipts/selection/SelectionChecks.txt) contains the types, quantifier order and axiom reports for the reduction from the actual tests. The [statement receipt](model-receipts/comparison/Statement.txt) records the expanded criteria equivalence. [GenericBridge](FirstJump/GenericBridge.lean) supplies the §7 count and the random witness at every prescribed generic given the interval result. [OrdinaryGenericBridge](FirstJump/OrdinaryGenericBridge.lean) discharges the Borel interval hypothesis with the proved quotient theorem.

The [§6 comparison](RECOVERY.md) records differences in the discrete argument, including the two density bounds and the order of choices. The [selection export](model-receipts/selection/Independent.txt) covers 42 roots and 7,106 declarations. Named and fresh checking, Lean's export checker, Nanoda and Lean4Lean passed. See the exact [root list](model-receipts/selection/Roots.tsv) and [export digest](model-receipts/selection/Export.sha256).

For a separate reconstruction of the pre-Estimates components using only the public manifest-listed model sources, run the following after the indicated builds.

```bash
source env.sh
python3 rebuild_model.py
cmp build/isolated-model.tsv model-receipts/isolated-model.tsv
```

The [isolated rebuild](model-receipts/isolated-model.tsv) matched all 175 object hashes, including 32 integration modules and 143 provider modules originally delivered in ten archives. The process compiles in a new tree with the monograph's public objects on the import path. Existing FirstJump objects serve only for comparison after compilation.

The [supplement](model-receipts/supplement/Independent.txt) checks 20 named results with 59,717 declarations, including the combined model and Borel statement comparisons and the new Borel §7 bridge. The final model-level §7 statement discharges the interval input with `FirstJump.Internal.interval`.

## Final model entry points

The [client and axiom reports](model-receipts/ad/ADChecks.txt) print the exact target definitions and all 35 theorem signatures. [FirstJump.Internal.tested_jump](FirstJump/ADMain.lean) uses `FirstJump.Internal.Estimates.for_receiver` for the very selection it gets from `FirstJump.ShiftedReceiver.from_tests`. The resulting declaration `FirstJump.Internal.tested_jump` has no estimate input. The [dependency table](model-receipts/ad/terms.tsv) shows the direct uses of these theorems. The [provider rebuild](model-receipts/ad/Provider.txt) reproduces all 63 Estimates objects.

The client relates ordinary degree graphs to the signed formulation with arbitrary representatives. It proves Theorem 1 (i) iff (ii), (i) iff (iii) and (i) iff (iv). The `first_jump` formulation gives equivalences of successive clauses. The strict interval conclusion uses the upper bound on a cone. The prescribed generic conclusion quantifies over every eligible random and separately supplies a witness.

[Named replay](model-receipts/ad/Named.txt) passed for ADMain and ADClient. The [fresh replay](model-receipts/ad/Fresh.txt) checked 9,871 declarations including 3,229 local ones in 240 FirstJump modules. The fresh environment included all local theorems in the import chain. A separate [export](model-receipts/ad/Export.sha256) for [35 roots](model-receipts/ad/Roots.tsv) passed Lean, Nanoda and Lean4Lean with [9,035 declarations](model-receipts/ad/Independent.txt). Both checks found only propext, Classical.choice and Quot.sound.
