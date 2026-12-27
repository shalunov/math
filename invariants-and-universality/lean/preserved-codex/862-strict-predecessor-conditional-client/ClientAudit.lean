import C862Receiver
open IU16410 IU823FO IU882
open IU862.Native IU862.Native.Arithmetic IU862.Native.Iteration
open IU862.Native.Iteration.Raw IU862.Native.Bridge IU862.Client
universe u
#check (IU862.Client.representation_from_commutation.{u} :
  ∀ {M : Model.{u}} {W : M.obj}, AD M → Ultra M (Deg M) W →
    IU851.Commutes M (Deg M) W →
    ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ W)
#check (IU862.Client.stable_commutes_with_coin.{u} :
  ∀ {M : Model.{u}} {L W f coin : M.obj}, AD M → IU851.Fair M coin →
    Martin M L → Maps M (Deg M) (Deg M) f → Pushes M (Deg M) L (Deg M) W f →
    Stable M f → ∀ H, IU851.Often M W fun y =>
      IU851.AEEqual M coin (IU851.hit M (Deg M) W H) (IU851.col M H y))
#check (IU862.Client.strict_predecessor_representation.{u} :
  ∀ {M : Model.{u}} {L : M.obj}, AD M → (¬ IU881.Freeze.failureCode M) →
    Ultra M (Deg M) L → Martin M L →
    ∀ W, Strict M (Deg M) L (Deg M) W →
      ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ W)
#check (IU862.Client.exclude_escape.{u} :
  ∀ {M : Model.{u}} {L : M.obj}, AD M → (¬ IU881.Freeze.failureCode M) →
    Ultra M (Deg M) L → Martin M L → ¬ PredecessorEscape M L)
#check (IU862.Client.one_sided_absorption_of_no_failureCode.{u} :
  ∀ M : Model.{u}, AD M → (¬ IU881.Freeze.failureCode M) →
    ∃ L, Ultra M (Deg M) L ∧ Martin M L ∧
      (∀ Y V, Ultra M Y V → (∀ x, ¬ M.mem (M.pair x x) V) →
        ∃ T, TensorLaw M (Deg M) Y L V T ∧ Strict M (ProdObj M (Deg M) Y) T (Deg M) L) ∧
      (∃ μ, NativeFair M μ ∧ (∀ ρ, NativeFair M ρ → ρ = μ) ∧
        Maps M (Deg M) (M.power (M.power (Deg M))) (shiftFamily M μ) ∧
        ∀ d, M.mem d (Deg M) → let W := read M (shiftFamily M μ) d
          (∀ a : Real M, degree a = d → W = shiftedLaw a μ) ∧
          Ultra M (Deg M) W ∧
          (∃ T, TensorLaw M (Deg M) (Deg M) W L T) ∧
          (∃ ν, BorelProbability M ν ∧ RowRepresentsDegreeLaw M ν W) ∧
          ∀ T ν, TensorLaw M (Deg M) (Deg M) W L T → BorelProbability M ν →
            RowRepresentsDegreeLaw M ν W →
            Ultra M (Arrays M M.omega) (powerLaw M ν) ∧
            (Projects M (Deg M) L (Deg M) W ↔
              Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
              Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ∧
            ((Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
              Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ↔
              Projects M (Deg M) L (Arrays M M.omega) (powerLaw M ν))) ∧
      (∀ W, Ultra M (Deg M) W →
        (∃ T, TensorLaw M (Deg M) (Deg M) W L T) ∧
        ∀ T, TensorLaw M (Deg M) (Deg M) W L T →
        (Strict M (Deg M) L (Deg M) W ↔
        Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
        Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T)) ∧
      (∀ F, WitnessBank M F → (∀ n : N M, ∃ U, Strict M (Deg M) L (Deg M) U ∧
          Pushes M (Deg M) L (Deg M) U (read M F n.v)) →
        ∃ W laws, GenuineRepresentingRows M laws W ∧
        (∀ n : N M, Pushes M (Deg M) L (Deg M) (read M W n.v) (read M F n.v)) ∧
        Strict M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) ∧
        Maps M (Deg M) (Arrays M M.omega) (FullOutcomeGraph M F) ∧
        Pushes M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) (FullOutcomeGraph M F) ∧
        ∀ laws', GenuineRepresentingRows M laws' W → ActualDegreeFull M laws = ActualDegreeFull M laws'))
#print IU881.Freeze.failureCode
#print IU881.Freeze.obstructs
#print IU862.Client.StableAt
#print IU862.Client.Stable
#print IU851.Commutes
#print IU851.Represents
#print IU862.Native.Arithmetic.RowRepresentsDegreeLaw
#print IU862.Native.Bridge.PredecessorEscape
#print axioms IU881.Freeze.slice_equiv
#print axioms IU881.Freeze.code_equiv
#print axioms IU881.Freeze.fubini
#print axioms IU881.Freeze.internal_sections
#print axioms IU851.printed_representation_8_5_1
#print axioms IU851.Join.positive_probability
#print axioms IU851.Join.pair_restore
#print axioms IU851.Join.fair_existsUnique
#print axioms IU852FO.null_code
#print axioms IU852FO.small_null
#print axioms IU852FO.null_union
#print axioms IU862.Native.Bridge.prescribed_diagonal
#print axioms IU862.Native.Bridge.native_turing_equivalence
#print axioms IU862.Native.Bridge.strict_misses
#print axioms IU862.Native.Bridge.no_escape_iff
#print axioms IU862.Native.Bridge.absorption_reduction
#print axioms IU862.Native.Bridge.one_sided_absorption_scope
#print axioms IU862.Client.ultra851
#print axioms IU862.Client.ProjectsDegree
#print axioms IU862.Client.degree_graph
#print axioms IU862.Client.fibre_indices
#print axioms IU862.Client.nativeLaw
#print axioms IU862.Client.native_probability
#print axioms IU862.Client.native_null
#print axioms IU862.Client.full_complement
#print axioms IU862.Client.native_row
#print axioms IU862.Client.representation_from_commutation
#print axioms IU862.Client.same_degrees
#print axioms IU862.Client.native_slice_map
#print axioms IU862.Client.translated_graph
#print axioms IU862.Client.constant_on_slice
#print axioms IU862.Client.comparison_table
#print axioms IU862.Client.StableAt
#print axioms IU862.Client.stable_extensions
#print axioms IU862.Client.stable_invariant
#print axioms IU862.Client.StableDegree
#print axioms IU862.Client.stable_definable
#print axioms IU862.Client.stable_cone
#print axioms IU862.Client.strict_stable
#print axioms IU862.Client.Admitted
#print axioms IU862.Client.admission_code
#print axioms IU862.Client.seen_at_level
#print axioms IU862.Client.admission_bound
#print axioms IU862.Client.thin_of_fair
#print axioms IU862.Client.null_of_fair
#print axioms IU862.Client.output_test
#print axioms IU862.Client.row_cone
#print axioms IU862.Client.diagonal_rows
#print axioms IU862.Client.Stable
#print axioms IU862.Client.stable_sections
#print axioms IU862.Client.stable_commutes_with_coin
#print axioms IU862.Client.stable_commutes
#print axioms IU862.Client.stable_represents
#print axioms IU862.Client.strict_predecessor_representation
#print axioms IU862.Client.exclude_escape
#print axioms IU862.Client.one_sided_absorption_of_no_failureCode
#print axioms IU842.printed_internal_raw_comparisons_8_4_2
#print axioms IU844.printed_internal_positive_part_8_4_4
#print axioms IU845.printed_internal_zero_one_8_4_5
