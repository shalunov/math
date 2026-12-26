import IU862NativePrefixMeasureAssembly

/-! On the actual countable array carrier, the finite tensor tests
cannot jointly miss both positive compact witnesses. This produces
degree-event zero-one and uniqueness without substituting raw tests
for degree events. The remaining analytic input is named explicitly. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 7400000
set_option maxRecDepth 7600

def BadPrefixBank (M : Model.{u}) (Pos : M.obj) :=
  InternalGraph M M.omega (fun n => ClopenDiff M (IU882.C M)
    (TapePrefixEvent M (S (asN M n)) (RawTest M Pos (asN M n))))

theorem badPrefixBank_graph (Pos : M.obj) :
    GraphOn M M.omega (BadPrefixBank M Pos) (fun n => ClopenDiff M (IU882.C M)
      (TapePrefixEvent M (S (asN M n)) (RawTest M Pos (asN M n)))) := by
  let j := Num.norm (V.root M)
  exact internal_graph_spec (vClopenDiff (V.const _) (vTapePrefixEvent j.s (vRawTest Pos j)))

theorem badPrefixBank_read (Pos : M.obj) (n : N M) :
    read M (BadPrefixBank M Pos) n.v =
      ClopenDiff M (IU882.C M) (TapePrefixEvent M (S n) (RawTest M Pos n)) := by
  rw [at_read (badPrefixBank_graph Pos) n.ok,asN_v]

theorem badPrefixBank_maps (Pos : M.obj) :
    Maps M M.omega (M.power (IU882.C M)) (BadPrefixBank M Pos) :=
  maps_of_graph (badPrefixBank_graph Pos)
    (fun _ _ => (M.power_spec _ _).mpr (tapeDiff_sub (fun _ e => e)))

theorem badPrefixBank_union_null {Borel laws Q W Pos : M.obj}
    (μ : CodedRowProbabilities M Borel laws) (ad : AD M) (tower : FiniteWeightTower M Q W)
    (analytic : CompactTestProducer M laws W)
    (localFull : ∀ n : N M, RawLocalFull M Pos (read M W n.v) n) :
    OuterCandidate M (ProductClopen M laws) (RosterUnion M (BadPrefixBank M Pos)) = M.empty := by
  apply outer_null_roster ad (numeric_product_content μ)
    (fun x h => ((rosterUnion_spec _ x).mp h).1) (badPrefixBank_maps Pos)
  · exact fun x h => ((rosterUnion_spec _ x).mp h).2
  · intro n
    rw [badPrefixBank_read]
    exact tensor_full_raw_complement_null ad tower analytic _ (fun x h => ((raw_test_spec Pos n x).mp h).1)
      (full_raw_test ad tower localFull n)

theorem passes_raw_tests_of_not_bad {Pos : M.obj} (x : Real M)
    (b : ¬ M.mem x.v (RosterUnion M (BadPrefixBank M Pos))) :
    ∀ n : N M, RawExtends M Pos n (Restrict M (S n).v (TapeDegrees M x)) := by
  intro n
  suffices h : M.mem (Restrict M (S n).v (TapeDegrees M x)) (RawTest M Pos n) from
    ((raw_test_spec Pos n _).mp h).2
  apply Classical.byContradiction
  intro no
  apply b
  have xmem : M.mem x.v (IU882.C M) := (C_spec _).mpr ⟨_,rfl⟩
  apply (rosterUnion_spec _ _).mpr
  refine ⟨xmem,n,?_⟩
  rw [badPrefixBank_read,clopenDiff_spec,tapePrefixEvent_spec,view_eq]
  exact ⟨xmem,fun h => no h.2⟩

theorem null_union_two {Borel laws A B : M.obj} (μ : CodedRowProbabilities M Borel laws)
    (a : M.sub A (IU882.C M)) (b : M.sub B (IU882.C M))
    (nulla : OuterCandidate M (ProductClopen M laws) A = M.empty)
    (nullb : OuterCandidate M (ProductClopen M laws) B = M.empty) :
    OuterCandidate M (ProductClopen M laws) (TapeUnion M A B) = M.empty := by
  have x := outer_cover_binary (numeric_product_content μ) a b
  rw [nulla,nullb,cut_add_zero (numerical_zero M)] at x
  exact M.ext _ _ (fun z => ⟨x z,fun h => (M.empty_spec z h).elim⟩)

theorem positive_outside_two_null {Borel laws A B : M.obj} (μ : CodedRowProbabilities M Borel laws)
    (a : M.sub A (IU882.C M)) (b : M.sub B (IU882.C M))
    (nulla : OuterCandidate M (ProductClopen M laws) A = M.empty)
    (nullb : OuterCandidate M (ProductClopen M laws) B = M.empty) :
    ∃ x : Real M, ¬ M.mem x.v A ∧ ¬ M.mem x.v B := by
  apply Classical.byContradiction
  intro no
  have U : TapeUnion M A B = IU882.C M := by
    apply M.ext
    intro t
    rw [tapeUnion_spec]
    exact ⟨fun d => d.elim (a t) (b t),fun d => by
      obtain ⟨x,rfl⟩ := (C_spec _).mp d
      apply Classical.byContradiction
      intro k
      exact no ⟨x,fun h => k (.inl h),fun h => k (.inr h)⟩⟩
  have e := null_union_two μ a b nulla nullb
  rw [U,outer_agrees_clopen (numeric_product_content μ) (clopen_full M),
    (numeric_product_content μ).2.2.1] at e
  exact zero_cut_ne_one M e.symm

theorem degree_null_alternative_of_compact_tests {Borel laws Q W : M.obj}
    (μ : CodedRowProbabilities M Borel laws) (ad : AD M) (tower : FiniteWeightTower M Q W)
    (analytic : CompactTestProducer M laws W) (A : M.obj) :
    ProductPush M laws A = M.empty ∨ ProductPush M laws (DegreeComp M A) = M.empty := by
  apply Classical.byContradiction
  intro no
  have p : ProductPush M laws A ≠ M.empty := fun e => no (.inl e)
  have q : ProductPush M laws (DegreeComp M A) ≠ M.empty := fun e => no (.inr e)
  obtain ⟨K,P,sub,_,cl,root,witness,localFull⟩ := analytic _ (degreePullback_sub A) p
  obtain ⟨L,Q',su,_,cr,root',witness',localFull'⟩ :=
    analytic _ (degreePullback_sub (DegreeComp M A)) q
  obtain ⟨x,a,b⟩ := positive_outside_two_null μ (fun x h => ((rosterUnion_spec _ x).mp h).1)
    (fun x h => ((rosterUnion_spec _ x).mp h).1)
    (badPrefixBank_union_null μ ad tower analytic localFull)
    (badPrefixBank_union_null μ ad tower analytic localFull')
  have d := tapeDegrees_arrays x
  obtain ⟨t,rep,h⟩ := raw_closed_witness ad d root
    (rowsOfTapeEvent_closed cl) witness (passes_raw_tests_of_not_bad x a)
  obtain ⟨s,rep',h'⟩ := raw_closed_witness ad d root'
    (rowsOfTapeEvent_closed cr) witness' (passes_raw_tests_of_not_bad x b)
  have e := rowsOfTapeEvent_projects sub _ d _ rep h
  have ne := rowsOfTapeEvent_projects su _ d _ rep' h'
  exact ((clopenDiff_spec _ _ _).mp ne).2 e

theorem degree_measurable_of_compact_tests {Borel laws Q W : M.obj}
    (μ : CodedRowProbabilities M Borel laws) (ad : AD M) (tower : FiniteWeightTower M Q W)
    (analytic : CompactTestProducer M laws W) : DegreeMeasurable M laws := by
  intro A _
  have e := degree_null_alternative_of_compact_tests μ ad tower analytic A
  unfold ProductPush at e
  rw [DegreeComp,degreePullback_comp] at e
  exact outer_null_either_caratheodory (degreePullback_sub A) e

theorem degree_zero_one_of_compact_tests {Borel laws Q W : M.obj}
    (μ : CodedRowProbabilities M Borel laws) (ad : AD M) (tower : FiniteWeightTower M Q W)
    (analytic : CompactTestProducer M laws W) : DegreeZeroOne M laws := by
  intro A h
  exact (degree_null_alternative_of_compact_tests μ ad tower analytic A).imp id
    (productPush_comp_empty_full μ (degree_measurable_of_compact_tests μ ad tower analytic) h)

theorem tapePrefixEvent_complement (n : N M) (A : M.obj) :
    TapePrefixEvent M n (ClopenDiff M (Arrays M n.v) A) =
      ClopenDiff M (IU882.C M) (TapePrefixEvent M n A) := by
  apply M.ext
  intro x
  rw [tapePrefixEvent_spec,clopenDiff_spec,clopenDiff_spec,tapePrefixEvent_spec]
  have a := array_restrict_mem (nat_sub_omega n) (tapeDegrees_arrays (view M x))
  exact ⟨fun ⟨b,_,c⟩ => ⟨b,fun h => c h.2⟩,fun ⟨b,c⟩ => ⟨b,a,fun h => c ⟨b,h⟩⟩⟩

theorem actual_initial_law_of_compact_tests {Borel laws Q W : M.obj}
    (μ : CodedRowProbabilities M Borel laws) (ad : AD M) (tower : FiniteWeightTower M Q W)
    (analytic : CompactTestProducer M laws W) : InitialLaw M (ActualDegreeFull M laws) Q := by
  intro n A h
  let B := inv M (Arrays M M.omega) (PrefixRestriction M n.v M.omega) A
  have b := inv_sub (Arrays M M.omega) (PrefixRestriction M n.v M.omega) A
  change M.mem A (read M Q n.v) ↔ M.mem B (ActualDegreeFull M laws)
  rw [actualDegreeFull_spec,and_iff_right b]
  have c := degree_measurable_of_compact_tests μ ad tower analytic
  constructor
  · intro e
    apply productPush_comp_empty_full μ c b
    rw [ProductPush,DegreeComp,degreePullback_comp,tapePrefixEvent_pull]
    exact tensor_full_raw_complement_null ad tower analytic n h e
  · intro e
    apply Classical.byContradiction
    intro notA
    let U := tower.1 n
    have sub := fun z t => ((clopenDiff_spec (Arrays M n.v) A z).mp t).1
    have d : M.mem (ClopenDiff M (Arrays M n.v) A) (read M Q n.v) := by
      apply (U.big_iff sub).mp
      rcases U.decide ((V.root M).mem (V.const A)) with yes|no
      · exact (notA ((U.big_iff h).mp yes)).elim
      · exact U.mono no (fun x h xN => (clopenDiff_spec _ _ _).mpr ⟨h,xN⟩)
    have k := tensor_full_raw_complement_null ad tower analytic n sub d
    rw [tapePrefixEvent_complement] at k
    have double : ClopenDiff M (IU882.C M) (ClopenDiff M (IU882.C M) (TapePrefixEvent M n A)) =
      TapePrefixEvent M n A := by
      apply M.ext
      intro x
      simp only [clopenDiff_spec]
      exact ⟨fun ⟨p,t⟩ => Classical.byContradiction (fun h => t ⟨p,h⟩),
        fun h => ⟨tapePrefixEvent_sub n A x h,fun t => t.2 h⟩⟩
    rw [double] at k
    have e0 : ProductPush M laws B = M.empty := by
      rw [ProductPush,tapePrefixEvent_pull]
      exact k
    exact zero_cut_ne_one M (e0.symm.trans e)

theorem actual_prefix_cover_of_compact_tests {laws Q W : M.obj}
    (ad : AD M) (tower : FiniteWeightTower M Q W) (analytic : CompactTestProducer M laws W) :
    PrefixCoverage M (ActualDegreeFull M laws) Q := by
  intro A m
  have h := (actualDegreeFull_spec _ _).mp m
  have z : ProductPush M laws A ≠ M.empty := by
    rw [h.2]
    exact Ne.symm (zero_cut_ne_one M)
  obtain ⟨K,Pos,sub,_,closed,root,witness,localFull⟩ := analytic _ (degreePullback_sub A) z
  exact ⟨RawTestBank M Pos,cover_of_raw_compact_sections ad root (rowsOfTapeEvent_closed closed)
    witness (rowsOfTapeEvent_projects sub) tower.1 tower.2.1 tower.2.2.1 localFull⟩

theorem degree_determination_from_actual_compact_test_producer {Borel laws Q W : M.obj}
    (μ : CodedRowProbabilities M Borel laws) (ad : AD M) (tower : FiniteWeightTower M Q W)
    (analytic : CompactTestProducer M laws W) :
    Ultra M (Arrays M M.omega) (ActualDegreeFull M laws) ∧
    InitialLaw M (ActualDegreeFull M laws) Q ∧
    ∀ U, Ultra M (Arrays M M.omega) U → InitialLaw M U Q → U = ActualDegreeFull M laws :=
  determination_receiver_8_6_1 ad μ
    (degree_measurable_of_compact_tests μ ad tower analytic)
    (degree_zero_one_of_compact_tests μ ad tower analytic)
    (actual_initial_law_of_compact_tests μ ad tower analytic)
    (actual_prefix_cover_of_compact_tests ad tower analytic)

end IU862.Native.Arithmetic
end
