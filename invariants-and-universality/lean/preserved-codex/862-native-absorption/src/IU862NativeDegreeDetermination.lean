import IU862NativeDegreeProjection

/-! The literal quotient-law receiver. Once completed measure and the
positive-section tests are available on this carrier, the same coded
product law is the unique law with these initial marginals. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 7000

def ActualDegreeFull (M : Model.{u}) (laws : M.obj) := collect M fun A =>
  M.sub A (Arrays M M.omega) ∧ ProductPush M laws A = CutOne M

theorem actualDegreeFull_spec (laws A : M.obj) :
    M.mem A (ActualDegreeFull M laws) ↔
      M.sub A (Arrays M M.omega) ∧ ProductPush M laws A = CutOne M := by
  apply collect_spec
  obtain ⟨S,h⟩ := sep (M.power (Arrays M M.omega)) ((vProductPush laws (V.root M)).eq (V.const (CutOne M)))
  exact ⟨S,fun x => (h x).trans (and_congr (M.power_spec _ _) Iff.rfl)⟩

def DegreeMeasurable (M : Model.{u}) (laws : M.obj) :=
  ∀ A, M.sub A (Arrays M M.omega) → Caratheodory M (OuterLaw M (ProductClopen M laws)) (DegreePullback M A)

def DegreeZeroOne (M : Model.{u}) (laws : M.obj) :=
  ∀ A, M.sub A (Arrays M M.omega) → ProductPush M laws A = M.empty ∨ ProductPush M laws A = CutOne M

def DegreeComp (M : Model.{u}) (A : M.obj) := ClopenDiff M (Arrays M M.omega) A

theorem degreeComp_sub (A : M.obj) : M.sub (DegreeComp M A) (Arrays M M.omega) :=
  fun _x e => ((clopenDiff_spec _ _ _).mp e).1

theorem degree_push_comp_sum {Borel laws : M.obj} (μ : CodedRowProbabilities M Borel laws)
    (c : DegreeMeasurable M laws) {A : M.obj} (a : M.sub A (Arrays M M.omega)) :
    CutAdd M (ProductPush M laws A) (ProductPush M laws (DegreeComp M A)) = CutOne M := by
  simp only [ProductPush,DegreeComp,degreePullback_comp]
  exact outer_complement_sum (numeric_product_content μ) (c A a)

theorem zero_cut_ne_one (M : Model.{u}) : M.empty ≠ CutOne M := by
  intro e
  have h : M.mem (qCode (qHalf (qOne M))) (CutOne M) := (rationalCut_has (qOne M) (qHalf (qOne M))).mpr (q_half_lt _)
  exact M.empty_spec _ (e.symm ▸ h)

theorem productPush_full_comp_zero {Borel laws : M.obj} (μ : CodedRowProbabilities M Borel laws)
    (c : DegreeMeasurable M laws) (d : DegreeZeroOne M laws)
    {A : M.obj} (a : M.sub A (Arrays M M.omega)) (h : ProductPush M laws A = CutOne M) :
    ProductPush M laws (DegreeComp M A) = M.empty := by
  rcases d _ (degreeComp_sub A) with e|e
  · exact e
  · have x := degree_push_comp_sum μ c a
    rw [h,e] at x
    exact (cut_not_absorb_positive (cutOne_mem M) (fun _ h => h) (qOne M)
      (fun z t => x ▸ t)).elim

theorem productPush_comp_empty_full {Borel laws : M.obj} (μ : CodedRowProbabilities M Borel laws)
    (c : DegreeMeasurable M laws)
    {A : M.obj} (a : M.sub A (Arrays M M.omega)) (h : ProductPush M laws (DegreeComp M A) = M.empty) :
    ProductPush M laws A = CutOne M := by
  have x := degree_push_comp_sum μ c a
  rwa [h,cut_add_zero (productPush_mem laws A)] at x

theorem productPush_empty_comp_full {Borel laws : M.obj} (μ : CodedRowProbabilities M Borel laws)
    (c : DegreeMeasurable M laws)
    {A : M.obj} (a : M.sub A (Arrays M M.omega)) (h : ProductPush M laws A = M.empty) :
    ProductPush M laws (DegreeComp M A) = CutOne M := by
  have x := degree_push_comp_sum μ c a
  rwa [h,cutAdd_comm (numerical_zero M) (productPush_mem laws (DegreeComp M A)),
    cut_add_zero (productPush_mem laws (DegreeComp M A))] at x

theorem degree_push_subadd {Borel laws : M.obj} (μ : CodedRowProbabilities M Borel laws) (A B : M.obj) :
    M.sub (ProductPush M laws (TapeUnion M A B))
      (CutAdd M (ProductPush M laws A) (ProductPush M laws B)) := by
  simp only [ProductPush,degreePullback_union]
  exact outer_cover_binary (numeric_product_content μ) (degreePullback_sub A) (degreePullback_sub B)

theorem full_coded_degree_ultrafilter {Borel laws : M.obj} (μ : CodedRowProbabilities M Borel laws)
    (c : DegreeMeasurable M laws) (d : DegreeZeroOne M laws) :
    Ultra M (Arrays M M.omega) (ActualDegreeFull M laws) := by
  refine ⟨fun A h => ((actualDegreeFull_spec _ _).mp h).1,?_ ,?_,?_,?_⟩
  · exact (actualDegreeFull_spec _ _).mpr ⟨fun _ h => h,productPush_one μ⟩
  · intro h
    exact zero_cut_ne_one M ((productPush_zero μ).symm.trans ((actualDegreeFull_spec _ _).mp h).2)
  · intro A B T fa fb sub all
    obtain ⟨sa,a⟩ := (actualDegreeFull_spec _ _).mp fa
    obtain ⟨sb,b⟩ := (actualDegreeFull_spec _ _).mp fb
    have ac := productPush_full_comp_zero μ c d sa a
    have bc := productPush_full_comp_zero μ c d sb b
    have tc : M.sub (DegreeComp M T) (TapeUnion M (DegreeComp M A) (DegreeComp M B)) := by
      intro p e
      rw [DegreeComp,clopenDiff_spec] at e
      obtain ⟨pa,nt⟩ := e
      apply (tapeUnion_spec _ _ _).mpr
      by_cases hit : M.mem p A
      · exact .inr ((clopenDiff_spec _ _ _).mpr ⟨pa,fun hb => nt (all p hit hb)⟩)
      · exact .inl ((clopenDiff_spec _ _ _).mpr ⟨pa,hit⟩)
    have r := degree_push_subadd μ (DegreeComp M A) (DegreeComp M B)
    rw [ac,bc,cut_add_zero (numerical_zero M)] at r
    have result : ProductPush M laws (DegreeComp M T) = M.empty :=
      M.ext _ _ fun x => ⟨fun h => r x (productPush_mono laws tc x h),fun h => (M.empty_spec x h).elim⟩
    exact (actualDegreeFull_spec _ _).mpr ⟨sub,productPush_comp_empty_full μ c sub result⟩
  · intro A s
    rcases d A s with zero|one
    · refine .inr ⟨DegreeComp M A,(actualDegreeFull_spec _ _).mpr
          ⟨degreeComp_sub A,productPush_empty_comp_full μ c s zero⟩,?_⟩
      exact fun x h => ((clopenDiff_spec _ _ _).mp h).2
    · exact .inl ((actualDegreeFull_spec _ _).mpr ⟨s,one⟩)

theorem determination_receiver_8_6_1 (ad : AD M) {Borel laws Q : M.obj}
    (μ : CodedRowProbabilities M Borel laws)
    (c : DegreeMeasurable M laws) (d : DegreeZeroOne M laws)
    (own : InitialLaw M (ActualDegreeFull M laws) Q)
    (cover : PrefixCoverage M (ActualDegreeFull M laws) Q) :
    Ultra M (Arrays M M.omega) (ActualDegreeFull M laws) ∧
    InitialLaw M (ActualDegreeFull M laws) Q ∧
    ∀ U, Ultra M (Arrays M M.omega) U → InitialLaw M U Q → U = ActualDegreeFull M laws := by
  let w := full_coded_degree_ultrafilter μ c d
  exact ⟨w,own,fun U hu hs => finite_marginal_uniqueness_of_ad_cover ad w hu hs cover⟩

end IU862.Native.Arithmetic
end
