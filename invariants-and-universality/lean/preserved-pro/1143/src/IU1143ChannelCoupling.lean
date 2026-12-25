module

public import IU1143PhysicalInterfaces
public import MeasureGeometry

@[expose] public section
open MeasureTheory Set Function Topology TopologicalSpace
open scoped ENNReal NNReal CompactlySupported

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

noncomputable section
set_option maxHeartbeats 600000

section ExtendTests
variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
variable [MeasurableSpace S] [BorelSpace S]

def clopenTest {U : Set S} (hU : IsClopen U) : C(S, ℝ) :=
  ⟨U.indicator (fun _ => 1), hU.continuous_indicator continuous_const⟩

omit [CompactSpace S] [T2Space S] in
theorem clopenTest_integral {U : Set S} (hU : IsClopen U) (m : Measure S) :
    (∫ x, clopenTest hU x ∂m) = m.real U := by
  change (∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂m) = _
  rw [integral_indicator hU.isOpen.measurableSet, setIntegral_const, smul_eq_mul, mul_one]

theorem clopenTest_radonize {U : Set S} (hU : IsClopen U) (m : FiniteMeasure S) :
    ((compactRadonize m).1 : Measure S) U = (m : Measure S) U := by
  let f : C_c(S,ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv (clopenTest hU)
  have he := compactRadonize_test m f
  change (∫ x, clopenTest hU x ∂((compactRadonize m).1 : Measure S)) =
    ∫ x, clopenTest hU x ∂(m : Measure S) at he
  rw [clopenTest_integral, clopenTest_integral] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

/-- Joint realization of full Borel clopen tests via the public compact Radon mass ball. -/
theorem actualClopenRadonWitness1143 {R : Type*}
    (b : ℝ≥0∞) (hb : b ≠ ∞) (U : R → Set S) (v : R → ℝ≥0∞)
    (hU : ∀ r, IsClopen (U r))
    (hWitness : ∀ T : Finset R, ∃ m : Measure S, m univ = b ∧ ∀ r ∈ T, m (U r) = v r) :
    ∃ α : Measure S, IsFiniteMeasure α ∧ α.Regular ∧ α univ = b ∧ ∀ r, α (U r) = v r := by
  classical
  let K : Set (CompactRadonFiniteMeasure S) := {ν | (ν.1 : Measure S) univ ≤ b}
  let D (r : R) : Set (CompactRadonFiniteMeasure S) := {ν |
    (ν.1 : Measure S).real (U r) = (v r).toReal}
  have hcont {A : Set S} (hA : IsClopen A) :
      Continuous (fun ν : CompactRadonFiniteMeasure S => (ν.1 : Measure S).real A) := by
    simp_rw [← clopenTest_integral hA]
    exact (FiniteMeasure.continuous_integral_continuousMap (clopenTest hA)).comp continuous_subtype_val
  have hD (r : R) : IsClosed (D r) := isClosed_eq (hcont (hU r)) continuous_const
  have hv (r : R) : v r ≠ ∞ := by
    obtain ⟨m, hm, htest⟩ := hWitness {r}
    rw [← htest r (Finset.mem_singleton_self r)]
    exact ne_top_of_le_ne_top hb ((measure_mono (subset_univ _)).trans_eq hm)
  have he (r : R) (ν : CompactRadonFiniteMeasure S) :
      ν ∈ D r ↔ (ν.1 : Measure S) (U r) = v r :=
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (hv r)
  let B : Set (CompactRadonFiniteMeasure S) := {ν | (ν.1 : Measure S).real univ = b.toReal}
  have hB : IsClosed B := isClosed_eq (hcont isClopen_univ) continuous_const
  have eB (ν : CompactRadonFiniteMeasure S) :
      ν ∈ B ↔ (ν.1 : Measure S) univ = b :=
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hb
  have hk : IsCompact K := compactRadon_budget_isCompact b hb
  obtain ⟨ν, ⟨_, hM⟩, hν⟩ := (hk.inter_right hB).inter_iInter_nonempty D hD (fun T => by
    obtain ⟨m, hm, htest⟩ := hWitness T
    let mf : FiniteMeasure S := ⟨m, ⟨hm.trans_lt (lt_top_iff_ne_top.mpr hb)⟩⟩
    have em : ((compactRadonize mf).1 : Measure S) univ = b := (compactRadonize_univ mf).trans hm
    refine ⟨compactRadonize mf, ⟨em.le, (eB _).mpr em⟩, Set.mem_iInter₂.mpr ?_⟩
    exact fun r hr => (he r _).mpr ((clopenTest_radonize (hU r) mf).trans (htest r hr)))
  exact ⟨ν.1, inferInstance, ν.2, (eB _).mp hM, fun r => (he r ν).mp (Set.mem_iInter.mp hν r)⟩

end ExtendTests

def clopenAlgebra (X : Type*) [TopologicalSpace X] : ConcreteSetAlgebra X where
  events := {C | IsClopen C}
  empty_mem := isClopen_empty
  compl_mem := fun _ h => IsClopen.compl h
  union_mem := fun _ _ h g => IsClopen.union h g

section Channel
variable {X Y K : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y)
variable (L : PositiveBandArrow (fun _ : K => μ) (fun _ : K => ν))

theorem channelRestriction_univ (hone : L.map μ = ν) : channelRestriction μ ν L univ = ν :=
  (finiteDecoder_congr (D := L.map) _ _ (Measure.restrict_univ (μ := μ))).trans hone

theorem channelRestriction_empty : channelRestriction μ ν L ∅ = 0 :=
  (finiteDecoder_congr (D := L.map) _ _ (Measure.restrict_empty (μ := μ))).trans L.zero

theorem channelRestriction_disjoint_grid {I : Type*} (s : Finset I) (C : I → Set X)
    (hm : ∀ i, MeasurableSet (C i)) (hd : Pairwise (Function.onFun Disjoint C)) :
    channelRestriction μ ν L (⋃ i ∈ s, C i) = ∑ i ∈ s, channelRestriction μ ν L (C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [channelRestriction_empty]
  | @insert i s hi ih =>
    have hd' : Disjoint (C i) (⋃ j ∈ s, C j) :=
      Set.disjoint_iUnion₂_right.mpr (fun j hj => hd (fun e => hi (e ▸ hj)))
    rw [Finset.sum_insert hi, ← ih]
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact (finiteDecoder_congr (D := L.map) _ _
      (Measure.restrict_union' (μ := μ) hd' (hm i))).trans (L.add _ _)

variable [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
local instance (priority := 10000) channelPairMS : MeasurableSpace (X × Y) := borel _
local instance (priority := 10000) channelPairBorel : BorelSpace (X × Y) := ⟨rfl⟩

def gridSet (S : Finset (clopenAlgebra X).Event) (t : S → Bool) : Set X :=
  (rawStonePatternCell (clopenAlgebra X) S t).1

def gridPiece (S : Finset (clopenAlgebra X).Event) (t : S → Bool) : Measure (X × Y) := by
  classical
  exact if h : (gridSet S t).Nonempty then
    (channelRestriction μ ν L (gridSet S t)).map (Prod.mk h.some) else 0

omit [BorelSpace X] in
theorem gridPiece_univ (S : Finset (clopenAlgebra X).Event) (t : S → Bool) :
    gridPiece μ ν L S t univ = channelRestriction μ ν L (gridSet S t) univ := by
  classical
  unfold gridPiece
  split
  · rename_i h
    have hf : Continuous (Prod.mk h.some : Y → X × Y) := continuous_const.prodMk continuous_id
    rw [Measure.map_apply hf.measurable MeasurableSet.univ, preimage_univ]
  · rename_i h
    rw [Set.not_nonempty_iff_eq_empty.mp h, channelRestriction_empty]
    simp

theorem gridPiece_test (S : Finset (clopenAlgebra X).Event) (t : S → Bool)
    (i : S) (B : Set Y) (hB : MeasurableSet B) :
    gridPiece μ ν L S t ((i.1).1 ×ˢ B) =
      if t i = true then channelRestriction μ ν L (gridSet S t) B else 0 := by
  classical
  unfold gridPiece
  split
  · rename_i h
    have hi : IsClopen (i.1).1 := i.1.2
    have hAB : MeasurableSet ((i.1).1 ×ˢ B) :=
      (continuous_fst.measurable hi.isOpen.measurableSet).inter (continuous_snd.measurable hB)
    have hf : Continuous (Prod.mk h.some : Y → X × Y) := continuous_const.prodMk continuous_id
    have ht := congrFun ((mem_rawStonePatternCell S t h.some).mp h.some_mem) i
    have hx : h.some ∈ (i.1).1 ↔ t i = true := by
      rw [← ht]
      simp [rawStoneEval]
    rw [Measure.map_apply hf.measurable hAB]
    by_cases he : t i = true
    · have ep : (Prod.mk h.some : Y → X × Y) ⁻¹' ((i.1).1 ×ˢ B) = B := by
        ext y
        exact ⟨fun h => h.2, fun hy => ⟨hx.mpr he, hy⟩⟩
      rw [ep, ite_eq_left he]
    · have ep : (Prod.mk h.some : Y → X × Y) ⁻¹' ((i.1).1 ×ˢ B) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun _ hy => he (hx.mp hy.1)
      rw [ep, measure_empty, ite_eq_right he]
  · rename_i h
    rw [Set.not_nonempty_iff_eq_empty.mp h, channelRestriction_empty]
    simp

theorem finite_left_grid_coupling_unwrapped1143 (hone : L.map μ=ν) (hMass : ν univ=μ univ)
    (S : Finset (clopenAlgebra X).Event) :
    ∃ β : Measure (X × Y),
      β univ=μ univ ∧
        ∀ A ∈ S,∀ B : Set Y,MeasurableSet B →
          β (A.1 ×ˢ B)=channelRestriction μ ν L A.1 B := by
  classical
  let a := clopenAlgebra X
  have hClopen (t : S → Bool) : IsClopen (gridSet S t) := (rawStonePatternCell a S t).2
  have hm (t : S → Bool) : MeasurableSet (gridSet S t) := (hClopen t).isClosed.measurableSet
  have hd : Pairwise (Function.onFun Disjoint (gridSet S)) := fun _ _ e => rawStonePatternCells_disjoint S e
  let β : Measure (X × Y) := ∑ t : S → Bool,gridPiece μ ν L S t
  have hβ : β univ=μ univ := by
    rw [show β=∑ t ∈ (Finset.univ : Finset (S → Bool)),gridPiece μ ν L S t from rfl,
      Measure.finsetSum_apply]
    simp only [gridPiece_univ]
    rw [← Measure.finsetSum_apply,← channelRestriction_disjoint_grid μ ν L _ _ hm hd]
    rw [show (⋃ t ∈ (Finset.univ : Finset (S → Bool)),gridSet S t)=univ from
      rawStonePatternCells_union S,channelRestriction_univ μ ν L hone,hMass]
  refine ⟨β,hβ,?_⟩
  intro A hA B hB
  let i : S := ⟨A,hA⟩
  change β ((i.1).1 ×ˢ B)=channelRestriction μ ν L (i.1).1 B
  rw [show β=∑ t ∈ (Finset.univ : Finset (S → Bool)),gridPiece μ ν L S t from rfl,
    Measure.finsetSum_apply]
  simp only [gridPiece_test μ ν L S _ i B hB,← Finset.sum_filter]
  rw [← Measure.finsetSum_apply,← channelRestriction_disjoint_grid μ ν L _ _ hm hd,
    show (⋃ t ∈ (Finset.univ : Finset (S → Bool)).filter (fun t => t i=true),gridSet S t) =
      (i.1).1 from rawStonePatternCells_select S i]


variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] [IsFiniteMeasure ν]

/-- One actual full-Borel regular α satisfying the old left-grid channel
laws, through the compact Radon mass ball. The
stronger arbitrary right-Borel input to each finite witness is retained. -/
theorem channel_has_actual_Radon_coupling_checked_finite_tests1143
    (hone : L.map μ = ν)
    (hMass : ∀ A : Set X, IsClopen A → channelRestriction μ ν L A univ = μ A)
    [μ.Regular] [ν.Regular]
    (hBasisX : IsTopologicalBasis {A : Set X | IsClopen A})
    (hBasisY : IsTopologicalBasis {A : Set Y | IsClopen A}) :
    ∃ α : Measure (X × Y), IsFiniteMeasure α ∧ α.Regular ∧
      α.map Prod.fst = μ ∧ α.map Prod.snd = ν ∧
      ∀ A B, IsClopen A → IsClopen B → α (A ×ˢ B) = channelRestriction μ ν L A B := by
  classical
  let R := (clopenAlgebra X).Event × (clopenAlgebra Y).Event
  let S (r : R) : Set (X × Y) := r.1.1 ×ˢ r.2.1
  let v (r : R) : ℝ≥0∞ := channelRestriction μ ν L r.1.1 r.2.1
  have hS (r : R) : IsClopen (S r) :=
    (show IsClopen r.1.1 from r.1.2).prod (show IsClopen r.2.1 from r.2.2)
  have hTot : ν univ = μ univ := by
    have h := hMass univ isClopen_univ
    rwa [channelRestriction_univ μ ν L hone] at h
  have hWitness (T : Finset R) :
      ∃ β : Measure (X × Y), β univ = μ univ ∧ ∀ r ∈ T, β (S r) = v r := by
    let A := T.image (fun r : R => r.1)
    obtain ⟨β, hβM, hβ⟩ := finite_left_grid_coupling_unwrapped1143 μ ν L hone hTot A
    refine ⟨β, hβM, ?_⟩
    intro r hr
    exact hβ r.1 (Finset.mem_image_of_mem _ hr) r.2.1
      ((show IsClopen r.2.1 from r.2.2).isOpen.measurableSet)
  obtain ⟨α, hFin, hReg, _, hRect⟩ :=
    actualClopenRadonWitness1143 (μ univ) (measure_ne_top μ _)
      S v hS hWitness
  let _ : IsFiniteMeasure α := hFin
  let _ : α.Regular := hReg
  have hrect (A : Set X) (B : Set Y) (hA : IsClopen A) (hB : IsClopen B) :
      α (A ×ˢ B) = channelRestriction μ ν L A B :=
    hRect (⟨A, hA⟩, ⟨B, hB⟩)
  have hX : α.map Prod.fst = μ := by
    let _ : (α.map Prod.fst).InnerRegular := Measure.InnerRegular.map_of_continuous continuous_fst
    let _ : (α.map Prod.fst).Regular := regular_of_finite_innerRegular _
    apply finiteRegular_eq_of_clopen_basis _ _ hBasisX
    intro A hA
    rw [Measure.map_apply continuous_fst.measurable hA.isOpen.measurableSet]
    exact (congrArg (fun C : Set (X × Y) => α C) (Set.prod_univ (s := A))).symm.trans
      ((hrect A univ hA isClopen_univ).trans (hMass A hA))
  have hY : α.map Prod.snd = ν := by
    let _ : (α.map Prod.snd).InnerRegular := Measure.InnerRegular.map_of_continuous continuous_snd
    let _ : (α.map Prod.snd).Regular := regular_of_finite_innerRegular _
    apply finiteRegular_eq_of_clopen_basis _ _ hBasisY
    intro B hB
    rw [Measure.map_apply continuous_snd.measurable hB.isOpen.measurableSet]
    exact (congrArg (fun C : Set (X × Y) => α C) (Set.univ_prod (t := B))).symm.trans
      ((hrect univ B isClopen_univ hB).trans
        (congrArg (fun m : Measure Y => m B) (channelRestriction_univ μ ν L hone)))
  exact ⟨α, hFin, hReg, hX, hY, hrect⟩

#print axioms finite_left_grid_coupling_unwrapped1143
#print axioms channel_has_actual_Radon_coupling_checked_finite_tests1143

end Channel

end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
