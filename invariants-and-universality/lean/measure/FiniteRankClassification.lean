module
public import RigidReconstruction
import all RigidReconstruction
import all FiniteSimplex
public section

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

theorem disjoint_matrix_rows_are_permutation {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (hc : Fintype.card I = Fintype.card J) (f : I→J→ℝ≥0∞)
    (hSum : ∀ i, (∑ j, f i j)=1)
    (hDis : ∀ i i' : I, i≠i' → ∀ j, f i j=0 ∨ f i' j=0) :
    ∃ σ : I ≃ J, ∀ i j, f i j=if σ i=j then 1 else 0 := by
  classical
  have hpos (i : I) : ∃ j, f i j≠0 := by
    by_contra! h
    simpa [h] using hSum i
  choose g hg using hpos
  have hgi : Injective g := by
    intro i i' e
    by_contra ne
    exact (hDis i i' ne (g i)).elim (hg i) (fun h => hg i' (e ▸ h))
  have hgs : Surjective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi,hc⟩ |>.2
  let σ := Equiv.ofBijective g ⟨hgi,hgs⟩
  have hz (i : I) (j : J) (h : g i≠j) : f i j=0 := by
    obtain ⟨i',e⟩ := hgs j
    have ne : i≠i' := fun k => h ((congrArg g k).trans e)
    exact (hDis i i' ne j).resolve_right (fun hb => hg i' (e.symm ▸ hb))
  have h₁ (i : I) : f i (g i)=1 := by
    rw [← hSum i,Finset.sum_eq_single (g i)]
    · intro j _ ne; exact hz i j ne.symm
    · simp
  refine ⟨σ,?_⟩
  intro i j
  change f i j=if g i=j then 1 else 0
  by_cases e : g i=j
  · subst j
    simpa using h₁ i
  · rw [ite_eq_right e]
    exact hz i j e

theorem disjoint_rectangular_matrix_rows_card_le {I J : Type*} [Fintype I] [Fintype J]
    (f : I→J→ℝ≥0∞) (hSum : ∀ i, (∑ j, f i j)=1)
    (hDis : ∀ i i' : I, i≠i' → ∀ j, f i j=0 ∨ f i' j=0) :
    Fintype.card I≤Fintype.card J := by
  classical
  have hpos (i : I) : ∃ j, f i j≠0 := by
    by_contra! h
    simpa [h] using hSum i
  choose g hg using hpos
  apply Fintype.card_le_of_injective g
  intro i i' e
  by_contra ne
  exact (hDis i i' ne (g i)).elim (hg i) (fun h => hg i' (e ▸ h))

variable {X : Type*} [MeasurableSpace X] {m : Measure X}
variable {n : ℕ}

theorem measurable_disjoint_matrix_permutation (f : Fin n→Fin n→X→ℝ≥0∞)
    (hf : ∀ i j, Measurable (f i j))
    (hSum : ∀ᵐ x ∂m, ∀ i, (∑ j, f i j x)=1)
    (hDis : ∀ᵐ x ∂m, ∀ i i', i≠i' → ∀ j, f i j x=0 ∨ f i' j x=0) :
    ∃ σ : X→Equiv.Perm (Fin n),
      @Measurable X (Equiv.Perm (Fin n)) _ ⊤ σ ∧
      ∀ᵐ x ∂m, ∀ i j, f i j x=if σ x i=j then 1 else 0 := by
  classical
  let good (x : X) := (∀ i, (∑ j, f i j x)=1) ∧
    (∀ i i', i≠i' → ∀ j, f i j x=0 ∨ f i' j x=0)
  have hg : ∀ᵐ x ∂m, good x := hSum.and hDis
  have existsPerm (x : X) (h : good x) : ∃ σ : Equiv.Perm (Fin n),
      ∀ i j, f i j x=if σ i=j then 1 else 0 :=
    disjoint_matrix_rows_are_permutation rfl (fun i j => f i j x) h.1 h.2
  let σ (x : X) : Equiv.Perm (Fin n) :=
    if h : good x then Classical.choose (existsPerm x h) else Equiv.refl _
  have hσ (x : X) (h : good x) : ∀ i j, f i j x=if σ x i=j then 1 else 0 := by
    rw [show σ x = Classical.choose (existsPerm x h) from dite_eq_left h]
    exact Classical.choose_spec (existsPerm x h)
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hmGood : MeasurableSet {x | good x} := by
    change MeasurableSet ({x | ∀ i, (∑ j, f i j x)=1} ∩
      {x | ∀ i i', i≠i' → ∀ j, f i j x=0 ∨ f i' j x=0})
    apply MeasurableSet.inter
    · rw [show {x | ∀ i, (∑ j, f i j x)=1} =
          ⋂ i, {x | (∑ j, f i j x)=1} from by ext x; simp]
      exact MeasurableSet.iInter (fun i => (Finset.measurable_sum _ (fun j _ => hf i j)) (measurableSet_singleton _))
    · rw [show {x | ∀ i i', i≠i' → ∀ j, f i j x=0 ∨ f i' j x=0} =
          ⋂ i, ⋂ i', ⋂ _ : i≠i', ⋂ j, ({x | f i j x=0} ∪ {x | f i' j x=0}) from by ext x; simp]
      exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun i' =>
        MeasurableSet.iInter (fun _ => MeasurableSet.iInter (fun j =>
          ((hf i j) (measurableSet_singleton _)).union ((hf i' j) (measurableSet_singleton _))))))
  refine ⟨σ,measurable_to_countable ?_,hg.mono hσ⟩
  intro y
  let π := σ y
  let Eπ : Set X := ⋂ i, ⋂ j, {x | f i j x=if π i=j then 1 else 0}
  have hEπ : MeasurableSet Eπ := MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
    (hf i j) (measurableSet_singleton _)))
  have e : σ ⁻¹' {σ y}=({x | good x}∩Eπ) ∪
      (if Equiv.refl _=π then {x | good x}ᶜ else ∅) := by
    ext x
    change σ x=π ↔ (good x ∧ x∈Eπ) ∨ _
    by_cases hx : good x
    · have hx' : x∈Eπ ↔ ∀ i j, f i j x=if π i=j then 1 else 0 := by simp [Eπ]
      rw [hx',and_iff_right hx]
      have hnot : x ∉ (if Equiv.refl _=π then {x | good x}ᶜ else ∅) := by split <;> simp [hx]
      rw [or_iff_left hnot]
      constructor
      · intro e; simpa only [e] using hσ x hx
      · intro h
        apply Equiv.ext
        intro i
        by_contra ne
        have h₁ := hσ x hx i (σ x i)
        have h₂ := h i (σ x i)
        rw [ite_eq_left rfl] at h₁
        rw [ite_eq_right (Ne.symm ne),h₁] at h₂
        exact one_ne_zero h₂
    · rw [show σ x = Equiv.refl _ from dite_eq_right hx]
      by_cases h : Equiv.refl _=π <;> simp [hx,h]
  rw [e]
  exact (hmGood.inter hEπ).union (by split <;> simp [hmGood.compl])

#print axioms disjoint_matrix_rows_are_permutation
#print axioms measurable_disjoint_matrix_permutation
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000
variable {S X Y I : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y→Measure S} {p : S→X} (hp : Measurable p)
variable {μ : Measure X} [IsFiniteMeasure μ] {L : Set X} {Xj : ℕ→Set X}
variable (z : PositiveSimplexNormalForm P p μ L Xj)

theorem mutuallySingular_densities_ae_disjoint {m v w : Measure X} [IsFiniteMeasure v] [IsFiniteMeasure w]
    {f g : X→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfv : m.withDensity f=v) (hgw : m.withDensity g=w) (hvw : v ⟂ₘ w) :
    ∀ᵐ x ∂m, f x=0 ∨ g x=0 := by
  obtain ⟨C,hC,hvC,hwC⟩ := hvw
  have h₁ : ∀ᵐ x ∂m.restrict C, f x=0 := by
    apply (lintegral_eq_zero_iff hf).mp
    rwa [← withDensity_apply f hC,hfv]
  have h₂ : ∀ᵐ x ∂m.restrict Cᶜ, g x=0 := by
    apply (lintegral_eq_zero_iff hg).mp
    rwa [← withDensity_apply g hC.compl,hgw]
  filter_upwards [(ae_restrict_iff' hC).mp h₁,(ae_restrict_iff' hC.compl).mp h₂] with x h₁' h₂'
  by_cases e : x∈C
  · exact Or.inl (h₁' e)
  · exact Or.inr (h₂' e)

include hp in
theorem PositiveSimplexNormalForm.unpackPositive_singular_coordinates
    {v w : Measure S} (hv : CountablyGeneratedAC P v) (hw : CountablyGeneratedAC P w)
    (hvw : v ⟂ₘ w) (j : ℕ) :
    z.unpackPositive v j ⟂ₘ z.unpackPositive w j := by
  obtain ⟨C,hC,hvC,hwC⟩ := hvw
  obtain ⟨B,hB,hEq⟩ := z.trace j C hC
  have h₁ := hEq.filter_mono (z.coordinate_ac hv j).ae_le
  have h₂ := hEq.filter_mono (z.coordinate_ac hw j).ae_le
  refine ⟨B,hB,?_,?_⟩
  · rw [PositiveSimplexNormalForm.unpackPositive,Measure.map_apply hp hB,← measure_congr h₁]
    exact Measure.restrict_le_self C |>.trans_eq hvC |>.antisymm zero_le
  · rw [PositiveSimplexNormalForm.unpackPositive,Measure.map_apply hp hB.compl,preimage_compl,
      ← measure_congr h₂.compl]
    exact Measure.restrict_le_self Cᶜ |>.trans_eq hwC |>.antisymm zero_le

include hp in
theorem PositiveSimplexNormalForm.unpackPositive_sum_on_patch
    {B : Set X} (hB : MeasurableSet B) (hBL : B⊆L) (_hL : MeasurableSet L)
    {v : Measure S} (hv : CountablyGeneratedAC P v) (hm : v.map p=μ.restrict B) :
    Measure.sum (z.unpackPositive v)=μ.restrict B := by
  have e : v.restrict (p ⁻¹' L)=v := by
    have eB := supported_by_base_restriction hp hB hm
    apply Measure.restrict_eq_self_of_ae_mem
    have hh : ∀ᵐ x ∂v, x∈p ⁻¹' B := by
      apply ae_iff.mpr
      change v (p ⁻¹' B)ᶜ=0
      rw [← preimage_compl,← Measure.map_apply hp hB.compl,hm,
        Measure.restrict_apply hB.compl,compl_inter_self,measure_empty]
    exact hh.mono (fun _ h => hBL h)
  have he := (z.decompose v hv)
  rw [e] at he
  calc
    Measure.sum (z.unpackPositive v) = (Measure.sum fun j => v.restrict (z.carrier j)).map p :=
      (Measure.map_sum hp.aemeasurable).symm
    _ = μ.restrict B := (congrArg (Measure.map p) he.symm).trans hm

include hp in
theorem PositiveSimplexNormalForm.unpackPositive_zero_of_inactive
    {B : Set X} (hB : MeasurableSet B) {v : Measure S}
    (hv : CountablyGeneratedAC P v) (hm : v.map p=μ.restrict B)
    (j : ℕ) (hj : μ (B∩Xj j)=0) (hX : MeasurableSet (Xj j)) :
    z.unpackPositive v j=0 := by
  have h₁ := ((Measure.map_mono Measure.restrict_le_self hp).trans_eq hm :
    z.unpackPositive v j ≤ μ.restrict B).absolutelyContinuous
  have h₂ := z.unpackPositive_ac hp hv j
  let a := z.unpackPositive v j
  have hBA : a Bᶜ=0 := h₁ (by rw [Measure.restrict_apply hB.compl,compl_inter_self,measure_empty])
  have hXA : a (Xj j)ᶜ=0 := h₂ (by rw [Measure.restrict_apply hX.compl,compl_inter_self,measure_empty])
  have hI : a (B∩Xj j)=0 := h₁ (by rw [Measure.restrict_apply (hB.inter hX),inter_assoc,inter_comm (Xj j) B,← inter_assoc,inter_self]; exact hj)
  have he : a univ=0 := by
    rw [← measure_add_measure_compl (hB.inter hX),hI,compl_inter,measure_union_null hBA hXA,zero_add]
  exact Measure.measure_univ_eq_zero.mp he

theorem finiteMeasure_rnDeriv_sum_ae_one {m : Measure X} [IsFiniteMeasure m]
    {J : Type*} [Fintype J] (γ : J→Measure X) [∀ j, IsFiniteMeasure (γ j)]
    (hAC : ∀ j, γ j≪m) (hs : Measure.sum γ=m) :
    ∀ᵐ x ∂m, (∑ j, (γ j).rnDeriv m x)=1 := by
  let f (j : J) := (γ j).rnDeriv m
  have hf (j : J) : Measurable (f j) := Measure.measurable_rnDeriv _ _
  have he : (∑' j, f j) = fun x => ∑ j, f j x := by
    funext x
    rw [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable),tsum_fintype]
  have hEq : m.withDensity (∑' j, f j)=m.withDensity 1 := by
    rw [withDensity_tsum hf,withDensity_one]
    exact (congrArg Measure.sum (funext (fun j => Measure.withDensity_rnDeriv_eq _ _ (hAC j)))).trans hs
  rw [he] at hEq
  exact (withDensity_eq_iff_of_sigmaFinite
    (Finset.measurable_sum _ (fun j _ => hf j)).aemeasurable measurable_const.aemeasurable).mp hEq

include hp in
theorem PositiveSimplexNormalForm.finite_patch_disjoint_rows_readout
    {B : Set X} (hB : MeasurableSet B) (hBL : B⊆L) (hL : MeasurableSet L)
    (hX : ∀ j, MeasurableSet (Xj j)) (k : ℕ)
    (hInactive : ∀ j, k≤j → μ (B∩Xj j)=0)
    [Fintype I] (v : I→Measure S)
    (hv : ∀ i, CountablyGeneratedAC P (v i)) (hm : ∀ i, (v i).map p=μ.restrict B)
    (hDis : ∀ i i' : I, i≠i' → v i ⟂ₘ v i') :
    let m := μ.restrict B
    let f (i : I) (j : Fin k) := (z.unpackPositive (v i) j).rnDeriv m
    (∀ᵐ x ∂m, ∀ i, (∑ j, f i j x)=1) ∧
    (∀ᵐ x ∂m, ∀ i i', i≠i' → ∀ j, f i j x=0 ∨ f i' j x=0) := by
  dsimp only
  let m := μ.restrict B
  let γ (i : I) (j : ℕ) := z.unpackPositive (v i) j
  let f (i : I) (j : Fin k) := (γ i j.1).rnDeriv m
  have hz (i : I) (j : ℕ) (hj : k≤j) : γ i j=0 :=
    z.unpackPositive_zero_of_inactive hp hB (hv i) (hm i) j (hInactive j hj) (hX j)
  have hγ (i : I) : Measure.sum (γ i)=m := z.unpackPositive_sum_on_patch hp hB hBL hL (hv i) (hm i)
  have hγf (i : I) : Measure.sum (fun j : Fin k => γ i j.1)=m := by
    ext C hC
    rw [← hγ i,Measure.sum_apply _ hC,Measure.sum_apply _ hC ,tsum_fintype]
    rw [Fin.sum_univ_eq_sum_range (fun j => γ i j C) k]
    symm
    exact tsum_eq_sum (fun j hj => by rw [hz i j (Nat.le_of_not_lt (fun h => hj (Finset.mem_range.mpr h)))]; rfl)
  have hLe (i : I) (j : ℕ) : γ i j≤m := (Measure.le_sum (γ i) j).trans_eq (hγ i)
  letI (i : I) (j : ℕ) : IsFiniteMeasure (γ i j) := isFiniteMeasure_of_le _ (hLe i j)
  have hms (i : I) (j : Fin k) : m.withDensity (f i j)=γ i j.1 :=
    Measure.withDensity_rnDeriv_eq _ _ ((hLe i j.1).absolutelyContinuous)
  refine ⟨ae_all_iff.mpr (fun i => finiteMeasure_rnDeriv_sum_ae_one (fun j : Fin k => γ i j.1)
    (fun j => (hLe i j.1).absolutelyContinuous) (hγf i)),?_⟩
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro i'
  by_cases e : i=i'
  · exact Eventually.of_forall (fun _ h => False.elim (h e))
  · have h₁ : ∀ᵐ x ∂m, ∀ j : Fin k, f i j x=0 ∨ f i' j x=0 :=
      ae_all_iff.mpr (fun j =>
        mutuallySingular_densities_ae_disjoint (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)
          (hms i j) (hms i' j) (z.unpackPositive_singular_coordinates hp (hv i) (hv i') (hDis i i' e) j.1))
    exact h₁.mono (fun x h _ => h)

#print axioms PositiveSimplexNormalForm.finite_patch_disjoint_rows_readout
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {S Ω X Z Y I : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem orderedSignedEquiv_preserves_singular_positive
    (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand T)
    (hE : ∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1)
    {u v : Measure S} [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : CountablyGeneratedAC P u) (hv : CountablyGeneratedAC P v)
    {u' v' : Measure Ω} [IsFiniteMeasure u'] [IsFiniteMeasure v']
    (hu' : CountablyGeneratedAC T u') (hv' : CountablyGeneratedAC T v')
    (e₁ : E (signedPositiveMember P u hu)=signedPositiveMember T u' hu')
    (e₂ : E (signedPositiveMember P v hv)=signedPositiveMember T v' hv')
    (hs : u ⟂ₘ v) : u' ⟂ₘ v' := by
  have hzero : u⊓v=0 := (Measure.mutuallySingular_iff_disjoint.mp hs).eq_bot
  have eg := orderedSignedEquiv_positive_inf_value E hE hu hv hu' hv' e₁ e₂
  have es : signedPositiveMember P (u⊓v) (hu.mono inf_le_left) = 0 :=
    Subtype.ext ((Measure.toSignedMeasure_congr hzero).trans Measure.toSignedMeasure_zero)
  rw [es,map_zero] at eg
  have he : u'⊓v'=0 := measure_of_toSigned_eq _ _ (eg.symm.trans Measure.toSignedMeasure_zero.symm)
  exact Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr he)

theorem disjoint_physical_measurable_carriers [Countable I] {v : I→Measure S}
    (h : Pairwise (onFun Measure.MutuallySingular v)) :
    ∃ C : I→Set S, (∀ i, MeasurableSet (C i)) ∧
      Pairwise (onFun Disjoint C) ∧ ∀ i, v i (C i)ᶜ=0 := by
  classical
  let A (i : I) (j : {j : I // j≠i}) := (h j.2).nullSet
  let B (i : I) := ⋂ j : {j : I // j≠i}, A i j
  have hB (i : I) : MeasurableSet (B i) := MeasurableSet.iInter (fun j => (h j.2).measurableSet_nullSet)
  have hFull (i : I) : v i (B i)ᶜ=0 := by
    change v i (⋂ j, A i j)ᶜ=0
    rw [compl_iInter]
    exact measure_iUnion_null (fun j => (h j.2).measure_compl_nullSet)
  have hNull (i j : I) (e : i≠j) : v i (B j)=0 :=
    measure_mono_null (iInter_subset _ (⟨i,e⟩ : {k // k≠j})) (h e).measure_nullSet
  let C (i : I) := B i \ ⋃ j : {j : I // j≠i}, B j.1
  refine ⟨C,fun i => (hB i).diff (MeasurableSet.iUnion (fun j => hB j.1)),?_,?_⟩
  · intro i j e
    apply disjoint_left.mpr
    intro x hi hj
    exact hi.2 (mem_iUnion.mpr ⟨⟨j,e.symm⟩,hj.1⟩)
  · intro i
    change v i (B i \ ⋃ j : {j : I // j≠i}, B j.1)ᶜ=0
    rw [compl_sdiff]
    exact measure_union_null (measure_iUnion_null (fun j : {j : I // j≠i} => hNull i j.1 j.2.symm)) (hFull i)

variable (hP : ∀ j, (P j).map p=μ) (hT : ∀ j, (T j).map q=ν)
variable (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
variable {A : Set X} {B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B)
variable (hAB : φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν hB)

include hA hB hAB in
theorem push_base_restriction_exact :
    pushAlongEventAlgebra φ (Measure.absolutelyContinuous_of_le
      (Measure.restrict_le_self (μ := μ) (s := A))) =
      (pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)).restrict B :=
  pushAlongEventAlgebra_restrict φ Measure.AbsolutelyContinuous.rfl hA hB hAB

include hp hq hP hT hA hB hAB in
/-- Actual normalized transport of partial rows in both directions, with
the physical reweight written into the signed equality. -/
theorem reconstruct_partial_row_bijection :
    let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
    let J := m.rnDeriv ν
    let U := baseReweightedFamily T q J
    letI : ∀ j, IsFiniteMeasure (U j) := reweightedFamily_finite_for_baseIso hq hT φ
    ∀ E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U,
      (∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1) →
      SignedEquivTransportsMarginals p q φ E →
      (∀ (u : Measure S) [IsFiniteMeasure u] (hu : PartialAvailableRow P p μ A u),
        ∃ (v : Measure Ω) (_hf : IsFiniteMeasure v) (_hv : PartialAvailableRow T q ν B v),
        ∃ (_hw : IsFiniteMeasure (v.withDensity (J∘q)))
          (hw : CountablyGeneratedAC U (v.withDensity (J∘q))),
            E (signedPositiveMember P u hu.1)=signedPositiveMember U (v.withDensity (J∘q)) hw) ∧
      (∀ (v : Measure Ω) [IsFiniteMeasure v] (_hv : PartialAvailableRow T q ν B v),
        ∃ (u : Measure S) (_hf : IsFiniteMeasure u) (hu : PartialAvailableRow P p μ A u),
        ∃ (_hw : IsFiniteMeasure (v.withDensity (J∘q)))
          (hw : CountablyGeneratedAC U (v.withDensity (J∘q))),
            E (signedPositiveMember P u hu.1)=signedPositiveMember U (v.withDensity (J∘q)) hw) := by
  dsimp only
  let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
  let J := m.rnDeriv ν
  let U := baseReweightedFamily T q J
  letI : ∀ j, IsFiniteMeasure (U j) := reweightedFamily_finite_for_baseIso hq hT φ
  intro E hO hMarg
  change signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U at E
  have hJ := pushBaseAlongEventAlgebra_J φ
  have hJm : Measurable J := Measure.measurable_rnDeriv _ _
  let K (x : Z) := (J x)⁻¹
  have hK : Measurable K := hJm.inv
  have hJ₁ : ν.withDensity J=m := hJ.1
  have hBV : (ν.restrict B).withDensity J=m.restrict B := by
    rw [← restrict_withDensity hB,hJ₁]
  have hVB : (m.restrict B).withDensity K=ν.restrict B := by
    rw [← hBV]
    have hb := ae_restrict_of_ae (hJ.2 : ∀ᵐ z ∂ν, 0<J z ∧ J z<⊤) (s := B)
    exact withDensity_inv_same hJm (hb.mono fun _ e => ne_of_gt e.1) (hb.mono fun _ e => ne_of_lt e.2)
  have hAM : pushAlongEventAlgebra φ (Measure.absolutelyContinuous_of_le
      (Measure.restrict_le_self (μ := μ) (s := A)))=m.restrict B :=
    push_base_restriction_exact φ hA hB hAB
  have hMpush (u : Measure S) (ha : u.map p≪μ) (hm : u.map p=μ.restrict A) :
      pushAlongEventAlgebra φ ha=m.restrict B := by
    exact (pushAlongEventAlgebra_congr_measure φ ha _ hm).trans hAM
  constructor
  · intro u huf hu
    letI := huf
    let u₀ := signedPositiveMember P u hu.1
    have ePos : 0≤(E u₀).1 := by
      rw [← show (E 0).1=0 from by simp]
      exact (hO 0 u₀).mpr (Measure.zero_le_toSignedMeasure _)
    obtain ⟨w,hwf,hw,he⟩ := exists_positive_measure_of_positive_signed ePos
    letI := hwf
    have hWM : w.map q=m.restrict B :=
      (hMarg u hu.1 (generatedAC_map_dominated hu.1 hp hP) w (congrArg Subtype.val he)).trans
        (hMpush u (generatedAC_map_dominated hu.1 hp hP) hu.2)
    let v := w.withDensity (K∘q)
    have hvM : v.map q=ν.restrict B := by
      change (w.withDensity (K∘q)).map q=_
      rw [map_withDensity_pullback_exact hq _ hK,hWM,hVB]
    have hvF : IsFiniteMeasure v := measure_solidHull_finite hq hvM.le
    letI := hvF
    have hWAC := (baseReweightedFamily_generated_iff hq hT hJm hJ.2 w).mp hw
    have hv : PartialAvailableRow T q ν B v :=
      ⟨hWAC.trans_ac (withDensity_absolutelyContinuous _ _),hvM⟩
    have hW : v.withDensity (J∘q)=w := by
      have h : ∀ᵐ z ∂w.map q, 0<J z ∧ J z<⊤ := by
        rw [hWM]
        exact ae_restrict_of_ae (hJ.2.filter_mono (pushAlongEventAlgebra_AC φ Measure.AbsolutelyContinuous.rfl).ae_le)
      have e := ae_of_ae_map hq.aemeasurable h
      have heK : ∀ᵐ s ∂w, K (q s)≠0 ∧ K (q s)≠⊤ := e.mono (fun _ hs =>
        ⟨ENNReal.inv_ne_zero.mpr (ne_of_lt hs.2),ne_of_lt (ENNReal.inv_lt_top.mpr hs.1)⟩)
      change (w.withDensity (K∘q)).withDensity (fun z => J (q z))=w
      simpa only [K,Function.comp_apply,inv_inv] using
        (withDensity_inv_same (hK.comp hq) (heK.mono fun _ e => e.1) (heK.mono fun _ e => e.2))
    letI : IsFiniteMeasure (v.withDensity (J∘q)) := hW.symm ▸ hwf
    have hgen : CountablyGeneratedAC U (v.withDensity (J∘q)) := hW.symm ▸ hw
    exact ⟨v,hvF,hv,inferInstance,hgen,he.trans (Subtype.ext (Measure.toSignedMeasure_congr hW.symm))⟩
  · intro v hvF hv
    letI := hvF
    let w := v.withDensity (J∘q)
    have hWM : w.map q=m.restrict B := by
      change (v.withDensity (J∘q)).map q=_
      rw [map_withDensity_pullback_exact hq _ hJm,hv.2,hBV]
    have hWF : IsFiniteMeasure w := measure_solidHull_finite hq hWM.le
    letI := hWF
    have hWG : CountablyGeneratedAC U w :=
      (baseReweightedFamily_generated_iff hq hT hJm hJ.2 w).mpr
        (hv.1.trans_ac (withDensity_absolutelyContinuous _ _))
    let w₀ := signedPositiveMember U w hWG
    have ePos : 0≤(E.symm w₀).1 := by
      change (0 : signedGeneratedBand P).1≤(E.symm w₀).1
      rw [← hO,LinearEquiv.apply_symm_apply,map_zero]
      exact Measure.zero_le_toSignedMeasure _
    obtain ⟨u,huf,hu,he⟩ := exists_positive_measure_of_positive_signed ePos
    letI := huf
    have e := (E.symm_apply_eq.mp he).symm
    have hAC := generatedAC_map_dominated hu hp hP
    have ePush := (hMarg u hu hAC w (congrArg Subtype.val e)).symm.trans hWM
    have ha : μ.restrict A≪μ := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    rw [← hAM] at ePush
    have hmu := le_antisymm ((pushAlongEventAlgebra_le_iff φ hAC ha).mp ePush.le)
      ((pushAlongEventAlgebra_le_iff φ ha hAC).mp ePush.ge)
    exact ⟨u,huf,⟨hu,hmu⟩,hWF,hWG,e⟩

#print axioms reconstruct_partial_row_bijection
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable (hP : ∀ j, (P j).map p=μ) (hT : ∀ j, (T j).map q=ν)
variable (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
variable {A : Set X} {B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B)
variable (hAB : φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν hB)

include hA hB hAB in
theorem eventAlgebra_positive_subpatch_image {C : Set X} (hCA : C⊆A)
    (hC : MeasurableSet C) (hpos : 0<μ C) :
    ∃ D ⊆ B, ∃ hD : MeasurableSet D, 0<ν D ∧
      φ (EventMeasureAlgebra.ofSet μ hC)=EventMeasureAlgebra.ofSet ν hD := by
  let a := φ (EventMeasureAlgebra.ofSet μ hC)
  let D := a.rep∩B
  have hD : MeasurableSet D := a.rep_measurable.inter hB
  have hLe : a≤EventMeasureAlgebra.ofSet ν hB := by
    rw [← hAB]
    exact φ.monotone (Measure.restrict_mono_set μ hCA)
  have hc : ν.restrict a.rep≤ν.restrict B := a.rep_restrict ▸ hLe
  have he : ∀ᵐ x ∂ν, x∈a.rep → x∈B :=
    (restrict_le_iff_event_aeLE ν a.rep_measurable hB).mp hc
  have e : EventMeasureAlgebra.ofSet ν hD=a := by
    rw [← show EventMeasureAlgebra.ofSet ν a.rep_measurable=a from Subtype.ext a.rep_restrict.symm]
    apply (EventMeasureAlgebra.ofSet_eq_iff ν hD a.rep_measurable).mpr
    filter_upwards [he] with x hx
    exact propext ⟨And.left,fun e => ⟨e,hx e⟩⟩
  refine ⟨D,inter_subset_right,hD,?_ ,e.symm⟩
  apply bot_lt_iff_ne_bot.mpr
  intro h0
  have hb := (eventMeasureAlgebra_ofSet_eq_bot_iff hD).mpr h0
  rw [e,← φ.map_bot] at hb
  exact (ne_of_gt hpos) ((eventMeasureAlgebra_ofSet_eq_bot_iff hC).mp (φ.injective hb))

include hq in
theorem base_reweight_singular_iff (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    {u v : Measure Ω} (hu : u.map q≪ν) (hv : v.map q≪ν) :
    let J := (pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)).rnDeriv ν
    (u.withDensity (J∘q)) ⟂ₘ (v.withDensity (J∘q)) ↔ u ⟂ₘ v := by
  intro J
  have hJm : Measurable J := Measure.measurable_rnDeriv _ _
  have hJ := pushBaseAlongEventAlgebra_J φ
  have hInv (w : Measure Ω) (hw : w.map q≪ν) :
      (w.withDensity (J∘q)).withDensity ((fun z => (J z)⁻¹)∘q)=w := by
    have e : ∀ᵐ z ∂w.map q, 0<J z ∧ J z<⊤ := hJ.2.filter_mono hw.ae_le
    have e' := ae_of_ae_map hq.aemeasurable e
    exact withDensity_inv_same (hJm.comp hq) (e'.mono fun _ e => ne_of_gt e.1)
      (e'.mono fun _ e => ne_of_lt e.2)
  constructor
  · intro h
    have h₁ : u≪u.withDensity (J∘q) := by
      have e := withDensity_absolutelyContinuous (u.withDensity (J∘q)) ((fun z => (J z)⁻¹)∘q)
      rwa [hInv u hu] at e
    have h₂ : v≪v.withDensity (J∘q) := by
      have e := withDensity_absolutelyContinuous (v.withDensity (J∘q)) ((fun z => (J z)⁻¹)∘q)
      rwa [hInv v hv] at e
    exact h.mono_ac h₁ h₂
  · exact fun h => h.mono_ac (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _)

include hp hq hP hT hA hB hAB in
theorem reconstruction_preserves_rank_tests (n : ℕ) :
    let J := (pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)).rnDeriv ν
    let U := baseReweightedFamily T q J
    letI : ∀ j, IsFiniteMeasure (U j) := reweightedFamily_finite_for_baseIso hq hT φ
    ∀ E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U,
      (∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1) →
      SignedEquivTransportsMarginals p q φ E →
      (RankObservedOn P p μ {C | MeasurableSet C} A n ↔
        RankObservedOn T q ν {C | MeasurableSet C} B n) := by
  dsimp only
  let J := (pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)).rnDeriv ν
  let U := baseReweightedFamily T q J
  letI : ∀ j, IsFiniteMeasure (U j) := reweightedFamily_finite_for_baseIso hq hT φ
  intro E hO hMarg
  change signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U at E
  constructor
  · rintro ⟨C,hCA,hC,hCp,D,hD,hDd,hRows⟩
    obtain ⟨C',hCB,hC',hC'p,hCC'⟩ := eventAlgebra_positive_subpatch_image φ hA hB hAB hCA hC hCp
    choose u hu huCar using hRows
    letI (i : Fin n) : IsFiniteMeasure (u i) := measure_solidHull_finite hp
      ((hu i).2.le.trans Measure.restrict_le_self)
    have h := (reconstruct_partial_row_bijection hp hq hP hT φ hC hC' hCC' E hO hMarg).1
    choose v hvf hv hwf hw he using (fun i => h (u i) (hu i))
    letI (i : Fin n) : IsFiniteMeasure (v i) := hvf i
    letI (i : Fin n) : IsFiniteMeasure ((v i).withDensity (J∘q)) := hwf i
    have hy (i : Fin n) : (v i).map q≪ν := ((hv i).2.le.trans Measure.restrict_le_self).absolutelyContinuous
    have hs : Pairwise (onFun Measure.MutuallySingular v) := by
      intro i j hij
      have htemp : u i ⟂ₘ u j := by
        refine ⟨D j,hD j,?_,huCar j⟩
        exact measure_mono_null (fun _ hx hy => (disjoint_left.mp (hDd hij)) hy hx) (huCar i)
      exact (base_reweight_singular_iff hq φ (hy i) (hy j)).mp
        (orderedSignedEquiv_preserves_singular_positive E hO (hu i).1 (hu j).1 (hw i) (hw j) (he i) (he j) htemp)
    obtain ⟨F,hF,hFd,hFv⟩ := disjoint_physical_measurable_carriers hs
    exact ⟨C',hCB,hC',hC'p,F,hF,hFd,fun i => ⟨v i,hv i,hFv i⟩⟩
  · rintro ⟨C',hCB,hC',hC'p,D,hD,hDd,hRows⟩
    obtain ⟨C,hCA,hC,hCp,hC'C⟩ := eventAlgebra_positive_subpatch_image φ.symm hB hA
      (φ.symm_apply_eq.mpr hAB.symm) hCB hC' hC'p
    have hCC' := (φ.symm_apply_eq.mp hC'C).symm
    choose v hv hvCar using hRows
    letI (i : Fin n) : IsFiniteMeasure (v i) := measure_solidHull_finite hq
      ((hv i).2.le.trans Measure.restrict_le_self)
    have h := (reconstruct_partial_row_bijection hp hq hP hT φ hC hC' hCC' E hO hMarg).2
    choose u huf hu hwf hw he using (fun i => h (v i) (hv i))
    letI (i : Fin n) : IsFiniteMeasure (u i) := huf i
    letI (i : Fin n) : IsFiniteMeasure ((v i).withDensity (J∘q)) := hwf i
    have hOi (z w : signedGeneratedBand U) : (E.symm z).1≤(E.symm w).1 ↔ z.1≤w.1 := by
      simpa only [LinearEquiv.apply_symm_apply] using (hO (E.symm z) (E.symm w)).symm
    have hs : Pairwise (onFun Measure.MutuallySingular u) := by
      intro i j hij
      have htemp : v i ⟂ₘ v j := by
        refine ⟨D j,hD j,?_,hvCar j⟩
        exact measure_mono_null (fun _ hx hy => (disjoint_left.mp (hDd hij)) hy hx) (hvCar i)
      exact orderedSignedEquiv_preserves_singular_positive E.symm hOi
        (hw i) (hw j) (hu i).1 (hu j).1 (E.symm_apply_eq.mpr (he i).symm)
        (E.symm_apply_eq.mpr (he j).symm) (htemp.mono_ac (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _))
    obtain ⟨F,hF,hFd,hFu⟩ := disjoint_physical_measurable_carriers hs
    exact ⟨C,hCA,hC,hCp,F,hF,hFd,fun i => ⟨u i,hu i,hFu i⟩⟩

#print axioms reconstruction_preserves_rank_tests
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators SignedVariation
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable (hP : ∀ j, (P j).map p=μ) (hT : ∀ j, (T j).map q=ν)
variable (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)

theorem rankLevels_ae_eq {n : ℕ} {A B : Set X}
    (hA : ObservationRankLevel P p μ {C | MeasurableSet C} n A)
    (hB : ObservationRankLevel P p μ {C | MeasurableSet C} n B) :
    A=ᵐ[μ] B := by
  apply ae_eq_set.mpr
  constructor
  · by_contra h
    have hD := hA.1.diff hB.1
    have e : (A\B)∩A=A\B := inter_eq_left.mpr sdiff_subset
    have e' : (A\B)∩B=∅ := by ext x; simp
    have ht := (hA.2 _ hD).mp (e.symm ▸ bot_lt_iff_ne_bot.mpr h)
    have h0 := (hB.2 _ hD).mpr ht
    rw [e',measure_empty] at h0
    exact lt_irrefl _ h0
  · by_contra h
    have hD := hB.1.diff hA.1
    have e : (B\A)∩B=B\A := inter_eq_left.mpr sdiff_subset
    have e' : (B\A)∩A=∅ := by ext x; simp
    have ht := (hB.2 _ hD).mp (e.symm ▸ bot_lt_iff_ne_bot.mpr h)
    have h0 := (hA.2 _ hD).mpr ht
    rw [e',measure_empty] at h0
    exact lt_irrefl _ h0

include hp hq hP hT in
theorem reconstruction_transports_rank_levels
    {n : ℕ} {R : Set X} {R' : Set Z}
    (hR : ObservationRankLevel P p μ {C | MeasurableSet C} n R)
    (hR' : ObservationRankLevel T q ν {C | MeasurableSet C} n R') :
    let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
    let U := baseReweightedFamily T q (m.rnDeriv ν)
    letI : ∀ j, IsFiniteMeasure (U j) := reweightedFamily_finite_for_baseIso hq hT φ
    ∀ E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U,
      (∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1) →
      SignedEquivTransportsMarginals p q φ E →
      φ (EventMeasureAlgebra.ofSet μ hR.1)=EventMeasureAlgebra.ofSet ν hR'.1 := by
  dsimp only
  intro E hO hMarg
  let a := φ (EventMeasureAlgebra.ofSet μ hR.1)
  let D := a.rep
  have hD : MeasurableSet D := a.rep_measurable
  have eD : EventMeasureAlgebra.ofSet ν hD=a := Subtype.ext a.rep_restrict.symm
  have hLev : ObservationRankLevel T q ν {C | MeasurableSet C} n D := by
    refine ⟨hD,?_⟩
    intro B hB
    let b := φ.symm (EventMeasureAlgebra.ofSet ν hB)
    let A := b.rep
    have hA : MeasurableSet A := b.rep_measurable
    have eb : EventMeasureAlgebra.ofSet μ hA=b := Subtype.ext b.rep_restrict.symm
    have hAB : φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν hB :=
      (congrArg φ eb).trans (φ.apply_symm_apply _)
    have hi : φ (EventMeasureAlgebra.ofSet μ (hA.inter hR.1))=
        EventMeasureAlgebra.ofSet ν (hB.inter hD) := by
      rw [← EventMeasureAlgebra.ofSet_inf μ hA hR.1,← EventMeasureAlgebra.ofSet_inf ν hB hD,φ.map_inf,hAB,eD]
    have hz : μ (A∩R)=0 ↔ ν (B∩D)=0 := by
      rw [← eventMeasureAlgebra_ofSet_eq_bot_iff (hA.inter hR.1),
        ← eventMeasureAlgebra_ofSet_eq_bot_iff (hB.inter hD),← hi,← φ.map_bot]
      exact ⟨fun h => congrArg φ h,fun h => φ.injective h⟩
    rw [show (0<ν (B∩D)) ↔ 0<μ (A∩R) by
      constructor
      · intro h
        exact bot_lt_iff_ne_bot.mpr (fun e => (ne_of_gt h) (hz.mp e))
      · intro h
        exact bot_lt_iff_ne_bot.mpr (fun e => (ne_of_gt h) (hz.mpr e))]
    exact (hR.2 A hA).trans (reconstruction_preserves_rank_tests hp hq hP hT φ hA hB hAB n E hO hMarg)
  exact eD.symm.trans ((EventMeasureAlgebra.ofSet_eq_iff ν hD hR'.1).mpr (rankLevels_ae_eq hLev hR'))

theorem rank_stratum_antitone_active {R : ℕ→Set X} (hR : Antitone R) {n j : ℕ} (hj : j<n) :
    R n \ R (n+1) ⊆ (⋃ k, R k \ R (k+1)) ∩ R (j+1) :=
  fun _ h => ⟨mem_iUnion.mpr ⟨n,h⟩,hR (Nat.succ_le_of_lt hj) h.1⟩

theorem rank_stratum_antitone_inactive {R : ℕ→Set X} (hR : Antitone R) {n j : ℕ} (hj : n≤j) :
    (R n \ R (n+1)) ∩ ((⋃ k, R k \ R (k+1)) ∩ R (j+1))=∅ := by
  ext x
  constructor
  · rintro ⟨⟨_,hn⟩,_,hj'⟩
    exact False.elim (hn (hR (Nat.succ_le_succ hj) hj'))
  · exact False.elim

theorem rankLevel_event_difference_image {A C : Set X} {B D : Set Z}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hAC : φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν hB)
    (hBD : φ (EventMeasureAlgebra.ofSet μ hC)=EventMeasureAlgebra.ofSet ν hD) :
    φ (EventMeasureAlgebra.ofSet μ (hA.diff hC))=EventMeasureAlgebra.ofSet ν (hB.diff hD) := by
  have hComp : φ (EventMeasureAlgebra.ofSet μ hC.compl)=EventMeasureAlgebra.ofSet ν hD.compl := by
    have hc : IsCompl (EventMeasureAlgebra.ofSet μ hC) (EventMeasureAlgebra.ofSet μ hC.compl) := by
      apply IsCompl.of_eq
      · rw [EventMeasureAlgebra.ofSet_inf]
        apply (eventMeasureAlgebra_ofSet_eq_bot_iff (hC.inter hC.compl)).mpr
        rw [inter_compl_self,measure_empty]
      · rw [EventMeasureAlgebra.ofSet_sup,← eventMeasureAlgebra_ofSet_univ_exact μ]
        apply Subtype.ext
        change μ.restrict (C∪Cᶜ) = μ.restrict univ
        rw [union_compl_self]
    have hd : IsCompl (EventMeasureAlgebra.ofSet ν hD) (EventMeasureAlgebra.ofSet ν hD.compl) := by
      apply IsCompl.of_eq
      · rw [EventMeasureAlgebra.ofSet_inf]
        apply (eventMeasureAlgebra_ofSet_eq_bot_iff (hD.inter hD.compl)).mpr
        rw [inter_compl_self,measure_empty]
      · rw [EventMeasureAlgebra.ofSet_sup,← eventMeasureAlgebra_ofSet_univ_exact ν]
        apply Subtype.ext
        change ν.restrict (D∪Dᶜ) = ν.restrict univ
        rw [union_compl_self]
    have h := hc.map φ
    rw [hBD] at h
    exact h.right_unique hd
  have h₁ := EventMeasureAlgebra.ofSet_inf μ hA hC.compl
  have h₂ := EventMeasureAlgebra.ofSet_inf ν hB hD.compl
  change φ (EventMeasureAlgebra.ofSet μ (hA.inter hC.compl))=
    EventMeasureAlgebra.ofSet ν (hB.inter hD.compl)
  rw [← h₁,← h₂,φ.map_inf,hAC,hComp]

#print axioms reconstruction_transports_rank_levels
#print axioms rankLevel_event_difference_image
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators SignedVariation
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {p : S→X} (hp : Measurable p)
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ j, (P j).map p=μ)

theorem abs_signed_event_le_variation (s : SignedMeasure S) {A : Set S} (hA : MeasurableSet A) :
    |s A| ≤ ‖s‖ := by
  rw [SignedVariation.norm_eq_value,SignedVariation.value,
    SignedMeasure.totalVariation,Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    s.apply_eq_posPart_real_sub_negPart_real hA]
  let u := s.toJordanDecomposition.posPart
  let v := s.toJordanDecomposition.negPart
  change |u.real A-v.real A|≤(u univ).toReal+(v univ).toReal
  have hu : u.real A ≤ (u univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  have hv : v.real A ≤ (v univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  have hu0 : 0 ≤ u.real A := ENNReal.toReal_nonneg
  have hv0 : 0 ≤ v.real A := ENNReal.toReal_nonneg
  apply abs_le.mpr
  constructor <;> linarith

def signedEventLinearMap (A : Set S) : signedGeneratedBand P →ₗ[ℝ] ℝ where
  toFun s := s.1 A
  map_add' s t := by change (s.1+t.1) A=s.1 A+t.1 A; exact add_apply _ _ _
  map_smul' a s := by change (a • s.1) A=a • s.1 A; exact smul_apply _ _ _

def signedEventContinuousLinear {A : Set S} (hA : MeasurableSet A) :
    signedGeneratedBand P →L[ℝ] ℝ :=
  (signedEventLinearMap A).mkContinuous 1 (fun s => by
    change |s.1 A|≤1*‖s.1‖
    rw [one_mul]
    exact abs_signed_event_le_variation s.1 hA)

theorem physicalSetwiseCompact_of_liftBanachWeak
    (hc : @IsCompact Y (liftBanachWeakTopology P) univ) :
    IsCompact (range (fun j => physicalSetwiseRead (P j))) := by
  letI : TopologicalSpace Y := liftBanachWeakTopology P
  have h : Continuous (fun j => physicalSetwiseRead (P j)) := by
    apply continuous_pi
    intro A
    have hA : MeasurableSet A.1 := A.2
    let f : signedGeneratedBand P →L[ℝ] ℝ := signedEventContinuousLinear hA
    have hF : @Continuous Y (signedGeneratedBand P) _ (banachWeakTopology (signedGeneratedBand P))
        (signedPhysicalRow P) := continuous_induced_dom
    have hC := (continuous_banachWeak_iff.mp hF) f
    convert hC using 1
    funext j
    exact (Measure.toSignedMeasure_apply_measurable hA).symm
  simpa only [image_univ] using hc.image h

include hp hP in
theorem weakCompact_lift_has_no_infinite_rank [Nonempty Y]
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (hc : @IsCompact Y (liftBanachWeakTopology P) univ)
    {R : ℕ→Set X} (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) :
    μ (⋂ n, R n)=0 := by
  by_contra h0
  obtain ⟨r,hr,hr'⟩ := exists_between (bot_lt_iff_ne_bot.mpr h0)
  let A := measurableConcreteSetAlgebra S
  have hAA : ∀ C ∈ A.events, MeasurableSet C := fun _ h => h
  obtain ⟨C,hCb⟩ := disjointObservations_sequence_above P hp μ hP hFull A hAA hR hr'
  exact disjointCapacity_obstruction_to_setwiseCompact P (fun i => (C.1 i).1)
    (fun i => (C.1 i).2) C.2 hr (ne_top_of_le_ne_top (measure_ne_top _ _) hr'.le)
    (fun i => lt_iSup_iff.mp (hCb i)) (physicalSetwiseCompact_of_liftBanachWeak hc)

theorem conull_finite_rank_of_no_infinite_rank {R : ℕ→Set X}
    (hAnti : Antitone R) (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (h0 : μ (⋂ n, R n)=0) :
    μ (⋃ n, R n \ R (n+1))ᶜ=0 := by
  have hR0 : μ (R 0)ᶜ=0 := by
    by_contra e
    have h : RankObservedOn P p μ {C | MeasurableSet C} (R 0)ᶜ 0 :=
      ⟨(R 0)ᶜ,subset_rfl,(hR 0).1.compl,bot_lt_iff_ne_bot.mpr e,
        Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    have he := (hR 0).2 _ (hR 0).1.compl |>.mpr h
    rw [compl_inter_self,measure_empty] at he
    exact lt_irrefl _ he
  let L := ⋃ n, R n \ R (n+1)
  have hSub : Lᶜ ⊆ (R 0)ᶜ ∪ ⋂ n, R n := by
    intro x hx
    by_cases e : x∈R 0
    · have h : x∈(L∩R 0)∪⋂ n, R n := by
        rw [rankLevel_finite_or_infinite hAnti 0]; exact e
      exact Or.inr (h.resolve_left (fun h => hx h.1))
    · exact Or.inl e
  exact measure_mono_null hSub (measure_union_null hR0 h0)

#print axioms weakCompact_lift_has_no_infinite_rank
#print axioms conull_finite_rank_of_no_infinite_rank
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators SignedVariation
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable (hP : ∀ j, (P j).map p=μ) (hT : ∀ j, (T j).map q=ν)
variable (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
variable {R : ℕ→Set X} {R' : ℕ→Set Z}
variable (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
variable (hR' : ∀ n, ObservationRankLevel T q ν {C | MeasurableSet C} n (R' n))
variable (hAnti : Antitone R) (hAnti' : Antitone R')

include hp hq hP hT hR hR' hAnti hAnti' in
/-- On each actual finite-rank stratum the physical images of the
normalized simplex rows form a measurable permutation of the target
local row-cells. The source and target bases need not be spatially related. -/
theorem reconstructed_finite_stratum_measurable_permutation
    (z : PositiveSimplexNormalForm P p μ (⋃ k, R k \ R (k+1))
      (fun j => (⋃ k, R k \ R (k+1)) ∩ R (j+1)))
    (z' : PositiveSimplexNormalForm T q ν (⋃ k, R' k \ R' (k+1))
      (fun j => (⋃ k, R' k \ R' (k+1)) ∩ R' (j+1)))
    (n : ℕ) :
    let A := R n \ R (n+1)
    let B := R' n \ R' (n+1)
    let U := baseReweightedFamily T q
      ((pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)).rnDeriv ν)
    let J := ((pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)).rnDeriv ν)
    letI : ∀ j, IsFiniteMeasure (U j) := reweightedFamily_finite_for_baseIso hq hT φ
    ∀ E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U,
      (∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1) →
      SignedEquivTransportsMarginals p q φ E →
      ∃ v : Fin n→Measure Ω, ∃ σ : Z→Equiv.Perm (Fin n),
        @Measurable Z (Equiv.Perm (Fin n)) _ ⊤ σ ∧
        (∀ i, PartialAvailableRow T q ν B (v i)) ∧
        (∀ i : Fin n,
          let u := (z.row i.1).restrict (p ⁻¹' A)
          let w := (v i).withDensity (J∘q)
          ∃ (_hu : IsFiniteMeasure u) (_hw : IsFiniteMeasure w)
            (hgu : CountablyGeneratedAC P u) (hgw : CountablyGeneratedAC U w),
            E (signedPositiveMember P u hgu)=signedPositiveMember U w hgw) ∧
        (∀ i j : Fin n, z'.unpackPositive (v i) j.1 =
          (ν.restrict B).restrict {y | σ y i=j}) := by
  dsimp only
  let A := R n \ R (n+1)
  let B := R' n \ R' (n+1)
  let L := ⋃ k, R k \ R (k+1)
  let L' := ⋃ k, R' k \ R' (k+1)
  let J := (pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)).rnDeriv ν
  let U := baseReweightedFamily T q J
  letI : ∀ j, IsFiniteMeasure (U j) := reweightedFamily_finite_for_baseIso hq hT φ
  intro E hO hMarg
  change signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U at E
  have hA : MeasurableSet A := (hR n).1.diff (hR (n+1)).1
  have hB : MeasurableSet B := (hR' n).1.diff (hR' (n+1)).1
  have hL' : MeasurableSet L' := MeasurableSet.iUnion (fun i => (hR' i).1.diff (hR' (i+1)).1)
  have hAB := rankLevel_event_difference_image φ (hR n).1 (hR (n+1)).1
    (hR' n).1 (hR' (n+1)).1
    (reconstruction_transports_rank_levels hp hq hP hT φ (hR n) (hR' n) E hO hMarg)
    (reconstruction_transports_rank_levels hp hq hP hT φ (hR (n+1)) (hR' (n+1)) E hO hMarg)
  let u (i : Fin n) := (z.row i.1).restrict (p ⁻¹' A)
  have hu (i : Fin n) : PartialAvailableRow P p μ A (u i) := by
    refine ⟨(z.generated i.1).mono Measure.restrict_le_self,?_⟩
    change ((z.row i.1).restrict (p ⁻¹' A)).map p=_
    rw [← Measure.restrict_map hp hA,z.marginal,Measure.restrict_restrict hA,
      inter_eq_left.mpr (rank_stratum_antitone_active hAnti i.2)]
  letI (i : Fin n) : IsFiniteMeasure (u i) := measure_solidHull_finite hp
    ((hu i).2.le.trans Measure.restrict_le_self)
  have h := (reconstruct_partial_row_bijection hp hq hP hT φ hA hB hAB E hO hMarg).1
  choose v hvf hv hwf hw he using (fun i => h (u i) (hu i))
  letI (i : Fin n) : IsFiniteMeasure (v i) := hvf i
  letI (i : Fin n) : IsFiniteMeasure ((v i).withDensity (J∘q)) := hwf i
  have hvDis (i i' : Fin n) (hne : i≠i') : v i ⟂ₘ v i' := by
    have hs : z.row i.1 ⟂ₘ z.row i'.1 :=
      ⟨z.carrier i'.1,z.measurableCarrier _,measure_mono_null
        (fun _ hx hy => disjoint_left.mp (z.disjoint (fun e => hne (Fin.ext e))) hy hx)
        (z.supported _),z.supported _⟩
    exact (base_reweight_singular_iff hq φ ((hv i).2.le.trans Measure.restrict_le_self).absolutelyContinuous
      ((hv i').2.le.trans Measure.restrict_le_self).absolutelyContinuous).mp
      (orderedSignedEquiv_preserves_singular_positive E hO (hu i).1 (hu i').1 (hw i) (hw i')
        (he i) (he i') (hs.mono Measure.restrict_le_self Measure.restrict_le_self))
  have hX (j : ℕ) : MeasurableSet (L'∩R' (j+1)) := hL'.inter (hR' (j+1)).1
  have hInactive (j : ℕ) (hj : n≤j) : ν (B∩(L'∩R' (j+1)))=0 := by
    change ν ((R' n \ R' (n+1))∩(L'∩R' (j+1)))=0
    rw [rank_stratum_antitone_inactive hAnti' hj,measure_empty]
  have hf := z'.finite_patch_disjoint_rows_readout hq hB
    (subset_iUnion (fun k => R' k \ R' (k+1)) n) hL' hX n hInactive v
    (fun i => (hv i).1) (fun i => (hv i).2) hvDis
  let m := ν.restrict B
  let f (i j : Fin n) := (z'.unpackPositive (v i) j.1).rnDeriv m
  have hfM (i j : Fin n) : Measurable (f i j) := Measure.measurable_rnDeriv _ _
  obtain ⟨σ,hσ,hEq⟩ := measurable_disjoint_matrix_permutation f hfM hf.1 hf.2
  refine ⟨v,σ,hσ,hv,fun i => ⟨inferInstance,hwf i,(hu i).1,hw i,he i⟩,?_⟩
  intro i j
  let γ := z'.unpackPositive (v i) j.1
  letI : IsFiniteMeasure γ := by
    change IsFiniteMeasure (((v i).restrict (z'.carrier j.1)).map q)
    infer_instance
  have hγ : γ≤m := (Measure.map_mono Measure.restrict_le_self hq).trans_eq (hv i).2
  have Eij : MeasurableSet {y | σ y i=j} := by
    let D : Set (Equiv.Perm (Fin n)) := {s | s i=j}
    exact hσ (show @MeasurableSet _ ⊤ D from trivial)
  calc
    γ = m.withDensity (f i j) := (Measure.withDensity_rnDeriv_eq _ _ hγ.absolutelyContinuous).symm
    _ = m.withDensity ({y | σ y i=j}.indicator 1) := withDensity_congr_ae (hEq.mono (fun x hx => by
      by_cases h : σ x i=j <;> simpa [h] using hx i j))
    _ = m.restrict {y | σ y i=j} := by rw [withDensity_indicator Eij,withDensity_one]

#print axioms reconstructed_finite_stratum_measurable_permutation
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
variable {a b : Measure X}

theorem pushAlongEventAlgebra_inverse_exact (ha : a≪μ) :
    pushAlongEventAlgebra φ.symm (pushAlongEventAlgebra_AC φ ha)=a := by
  ext A hA
  let b := φ (EventMeasureAlgebra.ofSet μ hA)
  have eB : φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν b.rep_measurable :=
    Subtype.ext b.rep_restrict
  exact (pushAlongEventAlgebra_apply φ.symm (pushAlongEventAlgebra_AC φ ha) hA).trans
    (pushAlongEventAlgebra_apply_image φ ha hA b.rep_measurable eB)

theorem pushAlongEventAlgebra_congr_AC (ha : a≪μ) (hb : b≪μ) (h : a≪b) :
    pushAlongEventAlgebra φ ha ≪ pushAlongEventAlgebra φ hb := by
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hz
  rw [pushAlongEventAlgebra_apply _ _ hB] at hz ⊢
  exact h hz

theorem measureSum_absolutelyContinuous_exact {I : Type*} {a : I→Measure X} (h : ∀ i, a i≪μ) :
    Measure.sum a≪μ := by
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hz
  rw [Measure.sum_apply _ hB]
  exact ENNReal.tsum_eq_zero.mpr (fun i => h i hz)

theorem pushAlongEventAlgebra_sum_exact {I : Type*} (a : I→Measure X)
    (h : ∀ i, a i≪μ) :
    pushAlongEventAlgebra φ (measureSum_absolutelyContinuous_exact h) =
      Measure.sum (fun i => pushAlongEventAlgebra φ (h i)) := by
  ext B hB
  rw [pushAlongEventAlgebra_apply _ _ hB,Measure.sum_apply _ hB,
    Measure.sum_apply _ (φ.symm (EventMeasureAlgebra.ofSet ν hB)).rep_measurable]
  apply tsum_congr
  intro i
  exact (pushAlongEventAlgebra_apply _ _ hB).symm

theorem pushAlongEventAlgebra_add_exact (ha : a≪μ) (hb : b≪μ) :
    pushAlongEventAlgebra φ (ha.add_left hb)=pushAlongEventAlgebra φ ha+pushAlongEventAlgebra φ hb := by
  ext B hB
  rw [pushAlongEventAlgebra_apply _ _ hB,Measure.add_apply,Measure.add_apply,
    pushAlongEventAlgebra_apply _ _ hB,pushAlongEventAlgebra_apply _ _ hB]

theorem pushAlongEventAlgebra_preserves_restricted_AC {A : Set X} {B : Set Z}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (e : φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν hB)
    (ha : a≪μ.restrict A) :
    pushAlongEventAlgebra φ (ha.trans Measure.restrict_le_self.absolutelyContinuous) ≪
      (pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)).restrict B := by
  rw [← push_base_restriction_exact φ hA hB e]
  exact pushAlongEventAlgebra_congr_AC φ _ _ ha

/-- Countably many positive physical coordinates in the simplex normal
form, with conull finite part written as total base mass. -/
@[expose] def RankedCoordinates (μ : Measure X) (A : ℕ→Set X) :=
  {a : ℕ→Measure X // Measure.sum a=μ ∧ ∀ j, a j≪μ.restrict (A j)}

theorem rankedCoordinates_ac {A : ℕ→Set X} (a : RankedCoordinates μ A) (j : ℕ) : a.1 j≪μ :=
  (a.2.2 j).trans Measure.restrict_le_self.absolutelyContinuous

theorem rankedCoordinates_finite {A : ℕ→Set X} (a : RankedCoordinates μ A) (j : ℕ) : IsFiniteMeasure (a.1 j) :=
  isFiniteMeasure_of_le _ ((Measure.le_sum a.1 j).trans_eq a.2.1)

variable {A : ℕ→Set X} {B : ℕ→Set Z}
variable (hA : ∀ j, MeasurableSet (A j)) (hB : ∀ j, MeasurableSet (B j))
variable (hAB : ∀ j, φ (EventMeasureAlgebra.ofSet μ (hA j))=EventMeasureAlgebra.ofSet ν (hB j))

include hA hB hAB in
def pushRankedCoordinates (a : RankedCoordinates μ A) :
    RankedCoordinates (pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)) B :=
  ⟨fun j => pushAlongEventAlgebra φ (rankedCoordinates_ac a j), by
    refine ⟨?_,fun j => pushAlongEventAlgebra_preserves_restricted_AC φ (hA j) (hB j) (hAB j) (a.2.2 j)⟩
    rw [← pushAlongEventAlgebra_sum_exact φ a.1 (rankedCoordinates_ac a)]
    exact pushAlongEventAlgebra_congr_measure φ _ _ a.2.1⟩

include hA hB hAB in
theorem pushRankedCoordinates_bijective :
    Bijective (pushRankedCoordinates φ hA hB hAB) := by
  let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
  have hm : m≪ν := pushAlongEventAlgebra_AC φ Measure.AbsolutelyContinuous.rfl
  have hInv : pushAlongEventAlgebra φ.symm hm=μ :=
    pushAlongEventAlgebra_inverse_exact φ Measure.AbsolutelyContinuous.rfl
  constructor
  · intro a b h
    apply Subtype.ext
    funext j
    have e := congrArg (fun c : RankedCoordinates m B => c.1 j) h
    change pushAlongEventAlgebra φ (rankedCoordinates_ac a j)=
      pushAlongEventAlgebra φ (rankedCoordinates_ac b j) at e
    exact le_antisymm ((pushAlongEventAlgebra_le_iff φ (rankedCoordinates_ac a j) (rankedCoordinates_ac b j)).mp e.le)
      ((pushAlongEventAlgebra_le_iff φ (rankedCoordinates_ac b j) (rankedCoordinates_ac a j)).mp e.ge)
  · intro b
    let c (j : ℕ) := pushAlongEventAlgebra φ.symm ((rankedCoordinates_ac b j).trans hm)
    have hSum : Measure.sum c=μ := by
      rw [show Measure.sum c=pushAlongEventAlgebra φ.symm
        (measureSum_absolutelyContinuous_exact (fun j => (rankedCoordinates_ac b j).trans hm)) from
          (pushAlongEventAlgebra_sum_exact φ.symm b.1 (fun j => (rankedCoordinates_ac b j).trans hm)).symm]
      exact (pushAlongEventAlgebra_congr_measure φ.symm _ hm b.2.1).trans hInv
    have hAC (j : ℕ) : c j≪μ.restrict (A j) := by
      have h₁ : b.1 j≪m.restrict (B j) := b.2.2 j
      have h₂ : m.restrict (B j)≪ν :=
        (Measure.restrict_le_self (μ := m)).absolutelyContinuous.trans hm
      have h₃ := pushAlongEventAlgebra_congr_AC φ.symm (h₁.trans h₂) h₂ h₁
      have he := pushAlongEventAlgebra_restrict φ.symm hm (hB j) (hA j)
        (φ.symm_apply_eq.mpr (hAB j).symm)
      rw [hInv] at he
      exact he ▸ h₃
    let a : RankedCoordinates μ A := ⟨c,hSum,hAC⟩
    refine ⟨a,Subtype.ext (funext fun j => ?_)⟩
    change pushAlongEventAlgebra φ (rankedCoordinates_ac a j)=b.1 j
    exact pushAlongEventAlgebra_inverse_exact φ.symm ((rankedCoordinates_ac b j).trans hm)

#print axioms pushRankedCoordinates_bijective
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 620000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {p : S→X} (hp : Measurable p)
variable {μ : Measure X} [IsFiniteMeasure μ] {L : Set X} {A : ℕ→Set X}
variable (z : PositiveSimplexNormalForm P p μ L A)
variable (hL : MeasurableSet L) (hLc : μ Lᶜ=0) (hA : ∀ j, A j⊆L)
variable (hP : ∀ j, (P j).map p=μ)

theorem measureRestrict_conull_eq {v : Measure S} {B : Set S} (hB : v Bᶜ=0) :
    v.restrict B=v := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hB)

include hp hL hLc hP in
theorem PositiveSimplexNormalForm.packPositive_unpack_conull
    {v : Measure S} [IsFiniteMeasure v] (hv : CountablyGeneratedAC P v) :
    z.packPositive (z.unpackPositive v)=v := by
  rw [z.packPositive_unpack hp v hv]
  apply measureRestrict_conull_eq
  rw [← preimage_compl,← Measure.map_apply hp hL.compl]
  exact (generatedAC_map_dominated hv hp hP) hLc

include hp in
theorem PositiveSimplexNormalForm.rankedPack_finite (a : RankedCoordinates μ A) :
    IsFiniteMeasure (z.packPositive a.1) := by
  letI (j : ℕ) : IsFiniteMeasure (a.1 j) := rankedCoordinates_finite a j
  have h := z.packPositive_marginal hp a.1 a.2.2
  rw [a.2.1] at h
  exact measure_solidHull_finite hp h.le

include hp hL hA in
theorem PositiveSimplexNormalForm.rankedPack_in_band (a : RankedCoordinates μ A) :
    CountablyGeneratedAC P (z.packPositive a.1) :=
  ((z.generatedBand_iff hp hL hA _).mp (z.packPositive_generated a.1)).1

include hp hL hA in
/-- Positive coefficient measures, rather than chosen representatives
of densities, give a bijection with the actual signed full-law set. -/
def PositiveSimplexNormalForm.packRankedLift
    (hFull : GeneratedCompleteLiftFamily P p μ) (a : RankedCoordinates μ A) :
    signedLiftSet P := by
  let v := z.packPositive a.1
  letI (j : ℕ) : IsFiniteMeasure (a.1 j) := rankedCoordinates_finite a j
  letI : IsFiniteMeasure v := z.rankedPack_finite hp a
  have hm : v.map p=μ := (z.packPositive_marginal hp a.1 a.2.2).trans a.2.1
  refine ⟨v.toSignedMeasure,?_⟩
  obtain ⟨i,hi⟩ := hFull v (z.rankedPack_in_band hp hL hA a) hm
  exact ⟨i,Measure.toSignedMeasure_congr hi⟩

include hp hL hA in
theorem PositiveSimplexNormalForm.packRankedLift_val
    (hFull : GeneratedCompleteLiftFamily P p μ) (a : RankedCoordinates μ A) :
    letI := z.rankedPack_finite hp a
    (z.packRankedLift hp hL hA hFull a).1=(z.packPositive a.1).toSignedMeasure := by
  rfl

include hp hL hA hLc hP in
theorem PositiveSimplexNormalForm.packRankedLift_bijective
    (hFull : GeneratedCompleteLiftFamily P p μ) :
    Bijective (z.packRankedLift hp hL hA hFull) := by
  constructor
  · intro a b e
    letI (j : ℕ) : IsFiniteMeasure (a.1 j) := rankedCoordinates_finite a j
    letI (j : ℕ) : IsFiniteMeasure (b.1 j) := rankedCoordinates_finite b j
    letI : IsFiniteMeasure (z.packPositive a.1) := z.rankedPack_finite hp a
    letI : IsFiniteMeasure (z.packPositive b.1) := z.rankedPack_finite hp b
    have h := congrArg (fun c : signedLiftSet P => c.1) e
    rw [z.packRankedLift_val hp hL hA hFull,z.packRankedLift_val hp hL hA hFull] at h
    have h' := measure_of_toSigned_eq _ _ h
    apply Subtype.ext
    funext j
    have e' := congrArg (fun v : Measure S => z.unpackPositive v j) h'
    rwa [z.unpackPositive_pack hp a.1 a.2.2,z.unpackPositive_pack hp b.1 b.2.2] at e'
  · intro b
    obtain ⟨i,hi⟩ := b.2
    let a : RankedCoordinates μ A :=
      ⟨z.unpackPositive (P i),
        (z.unpackPositive_sum_on_patch hp hL subset_rfl hL
          (CountablyGeneratedAC.generator P i) ((hP i).trans (measureRestrict_conull_eq hLc).symm)).trans
          (measureRestrict_conull_eq hLc),
        fun j => z.unpackPositive_ac hp (CountablyGeneratedAC.generator P i) j⟩
    refine ⟨a,Subtype.ext ?_⟩
    letI : IsFiniteMeasure (z.packPositive a.1) := z.rankedPack_finite hp a
    exact (z.packRankedLift_val hp hL hA hFull a).trans
      ((Measure.toSignedMeasure_congr (z.packPositive_unpack_conull hp hL hLc hP
        (CountablyGeneratedAC.generator P i))).trans hi)

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {p : S→X} (hp : Measurable p)
variable {μ : Measure X} [IsFiniteMeasure μ] {L : Set X} {A : ℕ→Set X}
variable (z : PositiveSimplexNormalForm P p μ L A)
variable (hL : MeasurableSet L) (hLc : μ Lᶜ=0) (hA : ∀ j, A j⊆L)
variable (hP : ∀ j, (P j).map p=μ)

theorem measure_sum_smul_exact {I : Type*} (a : I→Measure X) (c : ℝ≥0∞) :
    Measure.sum (fun i => c • a i)=c • Measure.sum a := by
  ext D hD
  rw [Measure.sum_apply _ hD,Measure.smul_apply,Measure.sum_apply _ hD]
  simp only [Measure.smul_apply,smul_eq_mul,ENNReal.tsum_mul_left]

def RankedCoordinates.mix (u v : RankedCoordinates μ A) (a b : ℝ≥0)
    (hab : a+b=1) : RankedCoordinates μ A :=
  ⟨fun j => (a : ℝ≥0∞) • u.1 j + (b : ℝ≥0∞) • v.1 j, by
    refine ⟨?_,fun j => ((u.2.2 j).smul_left (a : ℝ≥0∞)).add_left ((v.2.2 j).smul_left (b : ℝ≥0∞))⟩
    rw [← Measure.sum_add_sum,measure_sum_smul_exact,measure_sum_smul_exact,
      u.2.1,v.2.1,← add_smul,← ENNReal.coe_add,hab,ENNReal.coe_one,one_smul]⟩

include hp hL hA hLc hP in
theorem PositiveSimplexNormalForm.packRankedLift_mix
    (hFull : GeneratedCompleteLiftFamily P p μ) (u v : RankedCoordinates μ A)
    (a b : ℝ≥0) (hab : a+b=1) :
    (z.packRankedLift hp hL hA hFull (RankedCoordinates.mix u v a b hab)).1 =
      (a : ℝ) • (z.packRankedLift hp hL hA hFull u).1 +
      (b : ℝ) • (z.packRankedLift hp hL hA hFull v).1 := by
  letI := z.rankedPack_finite hp u
  letI := z.rankedPack_finite hp v
  letI := z.rankedPack_finite hp (RankedCoordinates.mix u v a b hab)
  rw [z.packRankedLift_val hp hL hA hFull,z.packRankedLift_val hp hL hA hFull,z.packRankedLift_val hp hL hA hFull]
  let t := (a : ℝ≥0∞) • z.packPositive u.1 + (b : ℝ≥0∞) • z.packPositive v.1
  have et : t=(a • z.packPositive u.1)+(b • z.packPositive v.1) := rfl
  letI : IsFiniteMeasure t := et.symm ▸ inferInstance
  letI (j : ℕ) := rankedCoordinates_finite u j
  letI (j : ℕ) := rankedCoordinates_finite v j
  have hG : CountablyGeneratedAC P t :=
    (((z.rankedPack_in_band hp hL hA u).smul _).add ((z.rankedPack_in_band hp hL hA v).smul _))
  have hU : z.unpackPositive t=(RankedCoordinates.mix u v a b hab).1 := by
    funext i
    change z.unpackPositive ((a : ℝ≥0∞) • _ + (b : ℝ≥0∞) • _) i =
      (a : ℝ≥0∞) • u.1 i + (b : ℝ≥0∞) • v.1 i
    rw [z.unpackPositive_add hp,z.unpackPositive_smul hp,z.unpackPositive_smul hp,
      z.unpackPositive_pack hp u.1 u.2.2,z.unpackPositive_pack hp v.1 v.2.2]
  have e := z.packPositive_unpack_conull hp hL hLc hP hG
  rw [hU] at e
  rw [Measure.toSignedMeasure_congr (e.trans et),Measure.toSignedMeasure_add,Measure.toSignedMeasure_smul,
    Measure.toSignedMeasure_smul,NNReal.smul_def,NNReal.smul_def]

variable {J : X→ℝ≥0∞} (hJ : Measurable J) (hJb : ∀ᵐ x ∂μ, 0<J x ∧ J x<⊤)

include hp hJ hJb hP in
/-- The same chart, with its physical rows reweighted by the common base change. -/
def PositiveSimplexNormalForm.reweightChart (hAm : ∀ j, MeasurableSet (A j)) :
    PositiveSimplexNormalForm (baseReweightedFamily P p J) p (μ.withDensity J) L A where
  carrier := z.carrier
  measurableCarrier := z.measurableCarrier
  disjoint := z.disjoint
  row j := (z.row j).withDensity (J∘p)
  generated j := (baseReweightedFamily_generated_iff hp hP hJ hJb _).mpr
    ((z.generated j).trans_ac (withDensity_absolutelyContinuous _ _))
  supported j := withDensity_absolutelyContinuous _ _ (z.supported j)
  marginal j := by rw [map_withDensity_pullback_exact hp _ hJ,z.marginal,restrict_withDensity (hAm j)]
  trace j C hC := by
    obtain ⟨D,hD,he⟩ := z.trace j C hC
    exact ⟨D,hD,he.filter_mono (withDensity_absolutelyContinuous _ _).ae_le⟩
  originalDomination j i := by
    change ((P j).withDensity (J∘p)).restrict (z.carrier i)≤(z.row i).withDensity (J∘p)
    rw [restrict_withDensity (z.measurableCarrier i)]
    apply Measure.le_iff.mpr
    intro D hD
    rw [withDensity_apply _ hD,withDensity_apply _ hD]
    exact lintegral_mono' (Measure.restrict_mono subset_rfl (z.originalDomination j i)) le_rfl
  decompose v hv := z.decompose v ((baseReweightedFamily_generated_iff hp hP hJ hJb v).mp hv)

include hp in
theorem PositiveSimplexNormalForm.packPositive_mono_finite
    (u v : ℕ→Measure X) [∀ j, IsFiniteMeasure (u j)] [∀ j, IsFiniteMeasure (v j)]
    (h : ∀ j, u j≤v j) : z.packPositive u≤z.packPositive v := by
  apply Measure.le_iff.mpr
  intro D hD
  rw [PositiveSimplexNormalForm.packPositive,PositiveSimplexNormalForm.packPositive,
    Measure.sum_apply _ hD,Measure.sum_apply _ hD]
  apply ENNReal.tsum_le_tsum
  intro j
  apply withDensity_mono
  have e := rnDeriv_le_of_le_finite (τ := μ.restrict (A j)) (h j)
  have e' : ∀ᵐ x ∂(z.row j).map p,
      (u j).rnDeriv (μ.restrict (A j)) x ≤ (v j).rnDeriv (μ.restrict (A j)) x := by
    rwa [z.marginal]
  exact ae_of_ae_map hp.aemeasurable e'

include hp hL hLc hA hP in
theorem PositiveSimplexNormalForm.packPositive_inf_finite
    (u v : ℕ→Measure X) [∀ j, IsFiniteMeasure (u j)] [∀ j, IsFiniteMeasure (v j)]
    [IsFiniteMeasure (z.packPositive u)] [IsFiniteMeasure (z.packPositive v)]
    (hu : ∀ j, u j≪μ.restrict (A j)) (hv : ∀ j, v j≪μ.restrict (A j)) :
    z.packPositive (fun j => u j⊓v j)=z.packPositive u⊓z.packPositive v := by
  let w := z.packPositive u⊓z.packPositive v
  have l : z.packPositive (fun j => u j⊓v j)≤w := le_inf
    (z.packPositive_mono_finite hp _ _ (fun _ => inf_le_left))
    (z.packPositive_mono_finite hp _ _ (fun _ => inf_le_right))
  have hGui : CountablyGeneratedAC P w := ((z.generatedBand_iff hp hL hA _).mp
    ((z.packPositive_generated u).mono inf_le_left)).1
  have hUw (j : ℕ) : z.unpackPositive w j≤u j := by
    rw [← z.unpackPositive_pack hp u hu j]
    exact Measure.map_mono (Measure.restrict_mono subset_rfl inf_le_left) hp
  have hVw (j : ℕ) : z.unpackPositive w j≤v j := by
    rw [← z.unpackPositive_pack hp v hv j]
    exact Measure.map_mono (Measure.restrict_mono subset_rfl inf_le_right) hp
  letI (j : ℕ) : IsFiniteMeasure (z.unpackPositive w j) := isFiniteMeasure_of_le _ (hUw j)
  have e := z.packPositive_unpack_conull hp hL hLc hP hGui
  refine le_antisymm l ?_
  change w≤z.packPositive (fun j => u j⊓v j)
  rw [← e]
  exact z.packPositive_mono_finite hp _ _ (fun j => le_inf (hUw j) (hVw j))

#print axioms PositiveSimplexNormalForm.packRankedLift_mix
#print axioms PositiveSimplexNormalForm.packPositive_inf_finite
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable (hP : ∀ j, (P j).map p=μ) (hT : ∀ j, (T j).map q=ν)
variable (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)

theorem pushAlongEventAlgebra_inf_exact {a b : Measure X} (ha : a≪μ) (hb : b≪μ) :
    pushAlongEventAlgebra φ (inf_le_left.absolutelyContinuous.trans ha : a⊓b≪μ) =
      pushAlongEventAlgebra φ ha⊓pushAlongEventAlgebra φ hb := by
  let d := pushAlongEventAlgebra φ ha⊓pushAlongEventAlgebra φ hb
  have hab : a⊓b≪μ := inf_le_left.absolutelyContinuous.trans ha
  have hd : d≪ν := inf_le_left.absolutelyContinuous.trans (pushAlongEventAlgebra_AC φ ha)
  have he : pushAlongEventAlgebra φ (pushAlongEventAlgebra_AC φ.symm hd)=d :=
    pushAlongEventAlgebra_inverse_exact φ.symm hd
  have h_left := (pushAlongEventAlgebra_le_iff φ (pushAlongEventAlgebra_AC φ.symm hd) ha).mp
    (he.symm ▸ (show d≤pushAlongEventAlgebra φ ha from inf_le_left))
  have h_right := (pushAlongEventAlgebra_le_iff φ (pushAlongEventAlgebra_AC φ.symm hd) hb).mp
    (he.symm ▸ (show d≤pushAlongEventAlgebra φ hb from inf_le_right))
  refine le_antisymm (le_inf ((pushAlongEventAlgebra_le_iff φ hab ha).mpr inf_le_left)
    ((pushAlongEventAlgebra_le_iff φ hab hb).mpr inf_le_right)) ?_
  change d≤pushAlongEventAlgebra φ hab
  rw [← he]
  exact (pushAlongEventAlgebra_le_iff φ _ hab).mpr (le_inf h_left h_right)

variable {A : ℕ→Set X} {B : ℕ→Set Z}
variable (hA : ∀ j, MeasurableSet (A j)) (hB : ∀ j, MeasurableSet (B j))
variable (hAB : ∀ j, φ (EventMeasureAlgebra.ofSet μ (hA j))=EventMeasureAlgebra.ofSet ν (hB j))

include hA hB hAB in
theorem pushRankedCoordinates_mix
    (u v : RankedCoordinates μ A) (a b : ℝ≥0) (hab : a+b=1) :
    pushRankedCoordinates φ hA hB hAB (RankedCoordinates.mix u v a b hab) =
    RankedCoordinates.mix (pushRankedCoordinates φ hA hB hAB u)
      (pushRankedCoordinates φ hA hB hAB v) a b hab := by
  apply Subtype.ext
  funext j
  change pushAlongEventAlgebra φ (rankedCoordinates_ac (RankedCoordinates.mix u v a b hab) j) =
    (a : ℝ≥0∞) • pushAlongEventAlgebra φ (rankedCoordinates_ac u j) +
      (b : ℝ≥0∞) • pushAlongEventAlgebra φ (rankedCoordinates_ac v j)
  have ea := (rankedCoordinates_ac u j).smul_left (a : ℝ≥0∞)
  have eb := (rankedCoordinates_ac v j).smul_left (b : ℝ≥0∞)
  exact (pushAlongEventAlgebra_congr_measure φ (rankedCoordinates_ac (RankedCoordinates.mix u v a b hab) j)
    (ea.add_left eb) rfl).trans ((pushAlongEventAlgebra_add_exact φ ea eb).trans
      (congrArg₂ (·+·) (pushAlongEventAlgebra_smul φ (rankedCoordinates_ac u j) (a : ℝ≥0∞))
        (pushAlongEventAlgebra_smul φ (rankedCoordinates_ac v j) (b : ℝ≥0∞))))

variable {L : Set X} {L' : Set Z} (hL : MeasurableSet L) (hL' : MeasurableSet L')
variable (hLc : μ Lᶜ=0)
variable (hAL : ∀ j, A j⊆L) (hBL : ∀ j, B j⊆L')
variable (z : PositiveSimplexNormalForm P p μ L A)

include hp hq hP hL hL' hLc hAL hBL hA hB hAB in
theorem rankedCharts_canonical_affine_isometry
    (hFullP : GeneratedCompleteLiftFamily P p μ) :
    let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
    ∀ (z' : PositiveSimplexNormalForm T q m L' B) (_hTc : m L'ᶜ=0)
      (_hTm : ∀ j, (T j).map q=m) (hFullT : GeneratedCompleteLiftFamily T q m),
      ∃ t : signedLiftSet P ≃ signedLiftSet T,
        IsAffineEquivOn (signedLiftSet_convex hp hP hFullP) t ∧
        (∀ u, t (z.packRankedLift hp hL hAL hFullP u) =
          z'.packRankedLift hq hL' hBL hFullT (pushRankedCoordinates φ hA hB hAB u)) ∧
        (∀ i i' j j', t (signedLiftMember P i)=signedLiftMember T j →
          t (signedLiftMember P i')=signedLiftMember T j' →
          overlapDistance (T j) (T j')=overlapDistance (P i) (P i')) := by
  dsimp only
  let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
  intro z' hTc hTm hFullT
  change PositiveSimplexNormalForm T q m L' B at z'
  let eL := Equiv.ofBijective (z.packRankedLift hp hL hAL hFullP)
    (z.packRankedLift_bijective hp hL hLc hAL hP hFullP)
  let eR := Equiv.ofBijective (z'.packRankedLift hq hL' hBL hFullT)
    (z'.packRankedLift_bijective hq hL' hTc hBL hTm hFullT)
  let eM := Equiv.ofBijective (pushRankedCoordinates φ hA hB hAB)
    (pushRankedCoordinates_bijective φ hA hB hAB)
  let t := (eL.symm.trans eM).trans eR
  have eq (u : RankedCoordinates μ A) : t (z.packRankedLift hp hL hAL hFullP u)=
      z'.packRankedLift hq hL' hBL hFullT (pushRankedCoordinates φ hA hB hAB u) := by
    change eR (eM (eL.symm (eL u)))=eR (eM u)
    rw [eL.symm_apply_apply]
  refine ⟨t,?_,eq,?_⟩
  · intro x y a b ha hb hab
    obtain ⟨u,rfl⟩ := eL.surjective x
    obtain ⟨v,rfl⟩ := eL.surjective y
    have hab' : a.toNNReal+b.toNNReal=1 := by rw [← Real.toNNReal_add ha hb,hab,Real.toNNReal_one]
    have hx : z.packRankedLift hp hL hAL hFullP (RankedCoordinates.mix u v a.toNNReal b.toNNReal hab') =
        (⟨a • (eL u).1+b • (eL v).1,(signedLiftSet_convex hp hP hFullP) (eL u).2 (eL v).2 ha hb hab⟩ :
          signedLiftSet P) := by
      apply Subtype.ext
      change (z.packRankedLift hp hL hAL hFullP (RankedCoordinates.mix u v a.toNNReal b.toNNReal hab')).1 =
        a • (z.packRankedLift hp hL hAL hFullP u).1 + b • (z.packRankedLift hp hL hAL hFullP v).1
      simpa only [Real.coe_toNNReal _ ha,Real.coe_toNNReal _ hb] using
        z.packRankedLift_mix hp hL hLc hAL hP hFullP u v a.toNNReal b.toNNReal hab'
    rw [← hx,eq,pushRankedCoordinates_mix]
    change (z'.packRankedLift hq hL' hBL hFullT
      (RankedCoordinates.mix (pushRankedCoordinates φ hA hB hAB u)
        (pushRankedCoordinates φ hA hB hAB v) _ _ hab')).1=_
    have hMix := z'.packRankedLift_mix hq hL' hTc hBL hTm hFullT
      (pushRankedCoordinates φ hA hB hAB u) (pushRankedCoordinates φ hA hB hAB v) a.toNNReal b.toNNReal hab'
    rw [Real.coe_toNNReal _ ha,Real.coe_toNNReal _ hb] at hMix
    have ht (w : RankedCoordinates μ A) : t (eL w)=
        z'.packRankedLift hq hL' hBL hFullT (pushRankedCoordinates φ hA hB hAB w) := eq w
    rw [ht,ht]
    exact hMix
  · intro i i' j j' h h'
    obtain ⟨u,hu⟩ := eL.surjective (signedLiftMember P i)
    obtain ⟨v,hv⟩ := eL.surjective (signedLiftMember P i')
    let u' := pushRankedCoordinates φ hA hB hAB u
    let v' := pushRankedCoordinates φ hA hB hAB v
    letI (k : ℕ) : IsFiniteMeasure (u.1 k) := rankedCoordinates_finite u k
    letI (k : ℕ) : IsFiniteMeasure (v.1 k) := rankedCoordinates_finite v k
    letI (k : ℕ) : IsFiniteMeasure (u'.1 k) := rankedCoordinates_finite u' k
    letI (k : ℕ) : IsFiniteMeasure (v'.1 k) := rankedCoordinates_finite v' k
    letI : IsFiniteMeasure (z.packPositive u.1) := z.rankedPack_finite hp u
    letI : IsFiniteMeasure (z.packPositive v.1) := z.rankedPack_finite hp v
    letI : IsFiniteMeasure (z'.packPositive u'.1) := z'.rankedPack_finite hq u'
    letI : IsFiniteMeasure (z'.packPositive v'.1) := z'.rankedPack_finite hq v'
    have eU : z.packPositive u.1=P i := measure_of_toSigned_eq _ _
      ((z.packRankedLift_val hp hL hAL hFullP u).symm.trans (congrArg Subtype.val hu))
    have eV : z.packPositive v.1=P i' := measure_of_toSigned_eq _ _
      ((z.packRankedLift_val hp hL hAL hFullP v).symm.trans (congrArg Subtype.val hv))
    have ex : t (eL u)=eR u' := eq u
    have ey : t (eL v)=eR v' := eq v
    rw [hu,h] at ex
    rw [hv,h'] at ey
    have eU' : z'.packPositive u'.1=T j := measure_of_toSigned_eq _ _
      ((z'.packRankedLift_val hq hL' hBL hFullT u').symm.trans (congrArg Subtype.val ex.symm))
    have eV' : z'.packPositive v'.1=T j' := measure_of_toSigned_eq _ _
      ((z'.packRankedLift_val hq hL' hBL hFullT v').symm.trans (congrArg Subtype.val ey.symm))
    have hmass : (T j) univ=(P i) univ := by
      have eT : (T j) univ=m univ := by
        simpa only [Measure.map_apply hq MeasurableSet.univ,preimage_univ] using
          congrArg (fun m : Measure Z => m univ) (hTm j)
      have eP : (P i) univ=μ univ := by
        simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ] using
          congrArg (fun m : Measure X => m univ) (hP i)
      exact eT.trans ((pushAlongEventAlgebra_univ φ Measure.AbsolutelyContinuous.rfl).trans eP.symm)
    rw [overlapDistance,overlapDistance,hmass]
    congr 2
    rw [← eU,← eV,← eU',← eV',← z.packPositive_inf_finite hp hL hLc hAL hP u.1 v.1 u.2.2 v.2.2,
      ← z'.packPositive_inf_finite hq hL' hTc hBL hTm u'.1 v'.1 u'.2.2 v'.2.2,
      z.packPositive_mass hp _ (fun k => inf_le_left.absolutelyContinuous.trans (u.2.2 k)),
      z'.packPositive_mass hq _ (fun k => inf_le_left.absolutelyContinuous.trans (u'.2.2 k))]
    apply tsum_congr
    intro k
    change (pushAlongEventAlgebra φ (rankedCoordinates_ac u k) ⊓
      pushAlongEventAlgebra φ (rankedCoordinates_ac v k)) univ=(u.1 k⊓v.1 k) univ
    rw [← pushAlongEventAlgebra_inf_exact φ (rankedCoordinates_ac u k) (rankedCoordinates_ac v k),
      pushAlongEventAlgebra_univ]

#print axioms rankedCharts_canonical_affine_isometry
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable (hP : ∀ j, (P j).map p=μ) (hT : ∀ j, (T j).map q=ν)
variable (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
variable {R : ℕ→Set X} {R' : ℕ→Set Z}
variable (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
variable (hR' : ∀ n, ObservationRankLevel T q ν {C | MeasurableSet C} n (R' n))

theorem conull_event_meet_exact {L K : Set X}
    (hL : MeasurableSet L) (hK : MeasurableSet K) (hc : μ Lᶜ=0) :
    EventMeasureAlgebra.ofSet μ (hL.inter hK)=EventMeasureAlgebra.ofSet μ hK := by
  apply (EventMeasureAlgebra.ofSet_eq_iff _ _ _).mpr
  have e : ∀ᵐ x ∂μ, x∈L := ae_iff.mpr hc
  filter_upwards [e] with x hx
  exact propext ⟨And.right,fun hy => ⟨hx,hy⟩⟩

def LiftOverlapIsometry (t : signedLiftSet P ≃ signedLiftSet T) : Prop :=
  ∀ i i' j j', t (signedLiftMember P i)=signedLiftMember T j →
    t (signedLiftMember P i')=signedLiftMember T j' →
    overlapDistance (T j) (T j')=overlapDistance (P i) (P i')

include hp hq hP hT hR hR' in
/-- The converse of the finite-rank invariant, with no map of underlying
base points. The same constructed affine map is an isometry when the
given event-algebra isomorphism preserves measure. -/
theorem finiteRank_baseRankIso_induces_affine_lifts
    (hFullP : GeneratedCompleteLiftFamily P p μ) (hFullT : GeneratedCompleteLiftFamily T q ν)
    (hφ : ∀ n, φ (EventMeasureAlgebra.ofSet μ (hR n).1)=EventMeasureAlgebra.ofSet ν (hR' n).1)
    (hLc : μ (⋃ k, R k \ R (k+1))ᶜ=0)
    (hTc : ν (⋃ k, R' k \ R' (k+1))ᶜ=0)
    (z : PositiveSimplexNormalForm P p μ (⋃ k, R k \ R (k+1))
      (fun j => (⋃ k, R k \ R (k+1))∩R (j+1)))
    (z' : PositiveSimplexNormalForm T q ν (⋃ k, R' k \ R' (k+1))
      (fun j => (⋃ k, R' k \ R' (k+1))∩R' (j+1))) :
    ∃ t : signedLiftSet P ≃ signedLiftSet T,
      IsAffineEquivOn (signedLiftSet_convex hp hP hFullP) t ∧
      ((∀ a, (φ a).1 univ=a.1 univ) → LiftOverlapIsometry t) := by
  let L := ⋃ k, R k \ R (k+1)
  let L' := ⋃ k, R' k \ R' (k+1)
  let A (j : ℕ) := L∩R (j+1)
  let B (j : ℕ) := L'∩R' (j+1)
  have hL : MeasurableSet L := MeasurableSet.iUnion (fun i => (hR i).1.diff (hR (i+1)).1)
  have hL' : MeasurableSet L' := MeasurableSet.iUnion (fun i => (hR' i).1.diff (hR' (i+1)).1)
  have hA (j : ℕ) : MeasurableSet (A j) := hL.inter (hR (j+1)).1
  have hB (j : ℕ) : MeasurableSet (B j) := hL'.inter (hR' (j+1)).1
  have hAB (j : ℕ) : φ (EventMeasureAlgebra.ofSet μ (hA j))=EventMeasureAlgebra.ofSet ν (hB j) := by
    rw [show EventMeasureAlgebra.ofSet μ (hA j)=EventMeasureAlgebra.ofSet μ (hR (j+1)).1 from
      conull_event_meet_exact hL (hR (j+1)).1 hLc,
      show EventMeasureAlgebra.ofSet ν (hB j)=EventMeasureAlgebra.ofSet ν (hR' (j+1)).1 from
      conull_event_meet_exact hL' (hR' (j+1)).1 hTc,hφ]
  let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
  let J := m.rnDeriv ν
  let U := baseReweightedFamily T q J
  letI : ∀ j, IsFiniteMeasure (U j) := reweightedFamily_finite_for_baseIso hq hT φ
  have hJm : Measurable J := Measure.measurable_rnDeriv _ _
  have hJ := pushBaseAlongEventAlgebra_J φ
  have hM : ν.withDensity J=m := hJ.1
  have hNU (j : Y) : (U j).map q=m := (baseReweightedFamily_marginal hq hT hJm j).trans hM
  have hFullU : GeneratedCompleteLiftFamily U q m := by
    rw [← hM]
    exact baseReweightedFamily_generated_complete hq hT hJm hJ.2 hFullT
  let zU : PositiveSimplexNormalForm U q m L' B :=
    hM ▸ z'.reweightChart hq hT hJm hJ.2 hB
  have hmLc : m L'ᶜ=0 := pushAlongEventAlgebra_AC φ Measure.AbsolutelyContinuous.rfl hTc
  obtain ⟨s,hs,_,hIso⟩ := rankedCharts_canonical_affine_isometry hp hq hP φ hA hB hAB
    hL hL' hLc (fun _ => inter_subset_left) (fun _ => inter_subset_left) z
    hFullP zU hmLc hNU hFullU
  obtain ⟨r,hr,her⟩ := affine_baseReweightEquiv T hq hT hJm hJ.2 hFullT
  let t := s.trans r.symm
  refine ⟨t,affineEquivOn_trans hs (isAffineEquivOn_symm hr (hL := signedLiftSet_convex hq hNU hFullU)),?_⟩
  intro hm i i' j j' e e'
  have eU (i : Y) (j : Y) (h : t (signedLiftMember P i)=signedLiftMember T j) :
      s (signedLiftMember P i)=signedLiftMember U j := by
    change r.symm (s (signedLiftMember P i))=signedLiftMember T j at h
    exact (r.symm_apply_eq.mp h).trans (her j)
  have hSame : U=T := by
    have hm' : m=ν := pushBaseAlongEventAlgebra_eq_of_mass φ hm
    have hJone : J =ᵐ[ν] (fun _ => 1) := by
      rw [show J = ν.rnDeriv ν from congrArg (fun a : Measure Z => a.rnDeriv ν) hm']
      exact Measure.rnDeriv_self ν
    funext j
    have hj : J =ᵐ[(T j).map q] (fun _ => 1) := by rwa [hT]
    exact (withDensity_congr_ae (ae_of_ae_map hq.aemeasurable hj)).trans withDensity_one
  simpa only [hSame] using hIso i i' j j' (eU i j e) (eU i' j' e')

#print axioms finiteRank_baseRankIso_induces_affine_lifts
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 680000
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable (hP : ∀ j, (P j).map p=μ) (hT : ∀ j, (T j).map q=ν)
variable (hFullP : GeneratedCompleteLiftFamily P p μ) (hFullT : GeneratedCompleteLiftFamily T q ν)

def liftRowIndex (t : signedLiftSet P ≃ signedLiftSet T) (i : Y) : Y :=
  Classical.choose (t (signedLiftMember P i)).2

theorem liftRowIndex_spec (t : signedLiftSet P ≃ signedLiftSet T) (i : Y) :
    signedLiftMember T (liftRowIndex t i)=t (signedLiftMember P i) :=
  Subtype.ext (Classical.choose_spec (t (signedLiftMember P i)).2)

theorem liftRowIndex_covers (t : signedLiftSet P ≃ signedLiftSet T) (j : Y) :
    ∃ i, T (liftRowIndex t i)=T j := by
  obtain ⟨x,hx⟩ := t.surjective (signedLiftMember T j)
  obtain ⟨i,hi⟩ := x.2
  refine ⟨i,measure_of_toSigned_eq _ _ ?_⟩
  exact congrArg (fun a : signedLiftSet T => a.1) ((liftRowIndex_spec t i).trans
    ((congrArg t (Subtype.ext hi)).trans hx))

def liftRowReindex (T : Y→Measure Ω) [∀ j, IsFiniteMeasure (T j)]
    (t : signedLiftSet P ≃ signedLiftSet T) (i : Y) : Measure Ω := T (liftRowIndex t i)

instance liftRowReindex_finite (t : signedLiftSet P ≃ signedLiftSet T) (i : Y) :
    IsFiniteMeasure (liftRowReindex T t i) := inferInstanceAs (IsFiniteMeasure (T (liftRowIndex t i)))

theorem liftRowReindex_signedLiftSet (t : signedLiftSet P ≃ signedLiftSet T) :
    signedLiftSet (liftRowReindex T t)=signedLiftSet T := by
  ext a
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨liftRowIndex t i,hi⟩
  · rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := liftRowIndex_covers t j
    exact ⟨i,(Measure.toSignedMeasure_congr hi).trans hj⟩

theorem liftRowReindex_generated (t : signedLiftSet P ≃ signedLiftSet T) (a : Measure Ω) :
    CountablyGeneratedAC (liftRowReindex T t) a ↔ CountablyGeneratedAC T a := by
  constructor
  · intro h
    exact h.of_generators (fun i => CountablyGeneratedAC.generator T (liftRowIndex t i))
  · intro h
    apply h.of_generators
    intro j
    obtain ⟨i,e⟩ := liftRowIndex_covers t j
    exact e ▸ CountablyGeneratedAC.generator (liftRowReindex T t) i

include hFullT in
theorem liftRowReindex_complete (t : signedLiftSet P ≃ signedLiftSet T) :
    GeneratedCompleteLiftFamily (liftRowReindex T t) q ν := by
  intro a hf ha hm
  obtain ⟨j,hj⟩ := hFullT a ((liftRowReindex_generated t a).mp ha) hm
  obtain ⟨i,hi⟩ := liftRowIndex_covers t j
  exact ⟨i,hi.trans hj⟩

theorem liftRowReindex_rank (t : signedLiftSet P ≃ signedLiftSet T) {R : Set Z} {n : ℕ}
    (hR : ObservationRankLevel T q ν {C | MeasurableSet C} n R) :
    ObservationRankLevel (liftRowReindex T t) q ν {C | MeasurableSet C} n R := by
  refine ⟨hR.1,fun B hB => (hR.2 B hB).trans ?_⟩
  constructor
  · rintro ⟨A,hAB,hA,hpos,C,hC,hCd,hRows⟩
    refine ⟨A,hAB,hA,hpos,C,hC,hCd,fun j => ?_⟩
    obtain ⟨a,ha,hq⟩ := hRows j
    exact ⟨a,⟨(liftRowReindex_generated t a).mpr ha.1,ha.2⟩,hq⟩
  · rintro ⟨A,hAB,hA,hpos,C,hC,hCd,hRows⟩
    refine ⟨A,hAB,hA,hpos,C,hC,hCd,fun j => ?_⟩
    obtain ⟨a,ha,hq⟩ := hRows j
    exact ⟨a,⟨(liftRowReindex_generated t a).mp ha.1,ha.2⟩,hq⟩

variable {R : ℕ→Set X} {R' : ℕ→Set Z}
variable (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
variable (hR' : ∀ n, ObservationRankLevel T q ν {C | MeasurableSet C} n (R' n))
variable (hR₂ : μ (R 2)ᶜ=0) (hR'₂ : ν (R' 2)ᶜ=0)

include hp hq hP hT hFullP hFullT hR hR' hR₂ hR'₂ in
theorem affine_bijection_recovers_finiteRank_invariant [Nonempty Y]
    (t : signedLiftSet P ≃ signedLiftSet T)
    (ht : IsAffineEquivOn (signedLiftSet_convex hp hP hFullP) t) :
    ∃ φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν,
      ∀ n, φ (EventMeasureAlgebra.ofSet μ (hR n).1)=EventMeasureAlgebra.ofSet ν (hR' n).1 := by
  let W := liftRowReindex T t
  have hWM (j : Y) : (W j).map q=ν := hT _
  have hWF := liftRowReindex_complete hFullT t
  have hWR (n : ℕ) := liftRowReindex_rank t (hR' n)
  let v : signedLiftSet T ≃ signedLiftSet W := Set.equivOfEq (liftRowReindex_signedLiftSet t).symm
  have hv : IsAffineEquivOn (signedLiftSet_convex hq hT hFullT) v := by
    intro x y a b ha hb hab
    rfl
  have hRow (j : Y) : (t.trans v) (signedLiftMember P j)=signedLiftMember W j :=
    Subtype.ext (congrArg (fun x : signedLiftSet T => x.1) (liftRowIndex_spec t j).symm)
  obtain ⟨φ,_,_,_,_,_,hUmap,hu,E,_,_,hTV,hO,_,hW⟩ :=
    affineLift_reconstruction_with_weighted_formula hp hq hP hWM hFullP hWF hR hR₂ hWR hR'₂
      (t.trans v) (affineEquivOn_trans ht hv) hRow
  refine ⟨φ,fun n => ?_⟩
  have hMarg := weightedFormula_lattice_isometry_transports_all_marginals hp hq φ hUmap E hW hO hTV
  exact reconstruction_transports_rank_levels hp hq hP hWM φ (hR n) (hWR n) E hO hMarg

include hp hq hP hT hFullP hFullT hR hR' hR₂ hR'₂ in
theorem isometry_recovers_finiteRank_measured_invariant [Nonempty Y]
    (t : signedLiftSet P ≃ signedLiftSet T) (ht : LiftOverlapIsometry t) :
    ∃ φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν,
      (∀ a, (φ a).1 univ=a.1 univ) ∧
      (∀ n, φ (EventMeasureAlgebra.ofSet μ (hR n).1)=EventMeasureAlgebra.ofSet ν (hR' n).1) := by
  let W := liftRowReindex T t
  have hWM (j : Y) : (W j).map q=ν := hT _
  have hWF := liftRowReindex_complete hFullT t
  have hWR (n : ℕ) := liftRowReindex_rank t (hR' n)
  have hIso (i j : Y) : overlapDistance (W i) (W j)=overlapDistance (P i) (P j) :=
    ht i j (liftRowIndex t i) (liftRowIndex t j) (liftRowIndex_spec t i).symm (liftRowIndex_spec t j).symm
  obtain ⟨ψ,⟨_,hψm⟩,_⟩ := metricLift_baseMeasureAlgebra hp hq hP hWM hFullP hWF hR hR₂ hWR hR'₂ hIso
  have hm : ν univ=μ univ := by
    have h := hψm ⊤
    rw [ψ.map_top] at h
    change _=_
    rw [← eventMeasureAlgebra_ofSet_univ_exact μ,← eventMeasureAlgebra_ofSet_univ_exact ν] at h
    change (ν.restrict univ) univ=(μ.restrict univ) univ at h
    simpa only [Measure.restrict_univ] using h
  have hMass (j : Y) : W j univ=P j univ := by
    have eW : (W j) univ=ν univ := by
      simpa only [Measure.map_apply hq MeasurableSet.univ,preimage_univ] using
        congrArg (fun m : Measure Z => m univ) (hWM j)
    have eP : (P j) univ=μ univ := by
      simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ] using
        congrArg (fun m : Measure X => m univ) (hP j)
    exact eW.trans (hm.trans eP.symm)
  obtain ⟨φ,_,hφm,_,hm',E,_,_,hTV,hO,_,hW⟩ :=
    metricLift_reconstruction_with_weighted_formula hp hq hP hWM hFullP hWF hR hR₂ hWR hR'₂ hMass hIso
  let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
  let J := m.rnDeriv ν
  let U := baseReweightedFamily W q J
  have hSame : U=W := by
    funext i
    have hJ : J =ᵐ[(W i).map q] (fun _ => 1) := by
      rw [hWM,show J=ν.rnDeriv ν from congrArg (fun a : Measure Z => a.rnDeriv ν) hm']
      exact Measure.rnDeriv_self ν
    exact (withDensity_congr_ae (ae_of_ae_map hq.aemeasurable hJ)).trans withDensity_one
  have hAux (V : Y→Measure Ω) [∀ i, IsFiniteMeasure (V i)] (hVU : V=U)
      (F : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand V)
      (hOrd : ∀ z w : signedGeneratedBand P, (F z).1≤(F w).1 ↔ z.1≤w.1)
      (hNorm : ∀ z : signedGeneratedBand P, (F z).1.totalVariation univ=z.1.totalVariation univ)
      (hForm : LiftWeightFormula P V p q φ F) (hMap : ∀ j, (V j).map q=m) :
      ∀ n, φ (EventMeasureAlgebra.ofSet μ (hR n).1)=EventMeasureAlgebra.ofSet ν (hR' n).1 := by
    subst V
    have hMarg := weightedFormula_lattice_isometry_transports_all_marginals hp hq φ hMap F hForm hOrd hNorm
    exact fun n => reconstruction_transports_rank_levels hp hq hP hWM φ (hR n) (hWR n) F hOrd hMarg
  exact ⟨φ,hφm,hAux W hSame.symm E hO hTV hW (fun j => (hWM j).trans hm'.symm)⟩

#print axioms affine_bijection_recovers_finiteRank_invariant
#print axioms isometry_recovers_finiteRank_measured_invariant
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators SignedVariation
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable (hP : ∀ j, (P j).map p=μ) (hT : ∀ j, (T j).map q=ν)
variable (hFullP : GeneratedCompleteLiftFamily P p μ) (hFullT : GeneratedCompleteLiftFamily T q ν)

include hq hT hFullT in
/-- Corollary 11.3.5, in the reduced branching presentation of the
printed subsection. Bare affine equivalence retains the event algebra
and its integer rank; total-variation isometry additionally retains
the base measure. The local permutation statement is proved above. -/
theorem weaklyCompact_lift_classification [Nonempty Y]
    (hWeakP : @IsCompact Y (liftBanachWeakTopology P) univ)
    (hWeakT : @IsCompact Y (liftBanachWeakTopology T) univ)
    {P₂ : Set X} {T₂ : Set Z}
    (hP₂ : ObservationRankLevel P p μ {C | MeasurableSet C} 2 P₂) (hP₂' : μ P₂ᶜ=0)
    (hT₂ : ObservationRankLevel T q ν {C | MeasurableSet C} 2 T₂) (hT₂' : ν T₂ᶜ=0) :
    ∃ (R : ℕ→Set X) (R' : ℕ→Set Z)
      (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
      (hR' : ∀ n, ObservationRankLevel T q ν {C | MeasurableSet C} n (R' n)),
      Antitone R ∧ Antitone R' ∧
      μ (⋃ k, R k \ R (k+1))ᶜ=0 ∧ ν (⋃ k, R' k \ R' (k+1))ᶜ=0 ∧
      ((∃ t : signedLiftSet P ≃ signedLiftSet T,
          IsAffineEquivOn (signedLiftSet_convex hp hP hFullP) t) ↔
        ∃ φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν,
          ∀ n, φ (EventMeasureAlgebra.ofSet μ (hR n).1)=EventMeasureAlgebra.ofSet ν (hR' n).1) ∧
      ((∃ t : signedLiftSet P ≃ signedLiftSet T, LiftOverlapIsometry t) ↔
        ∃ φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν,
          (∀ a, (φ a).1 univ=a.1 univ) ∧
          (∀ n, φ (EventMeasureAlgebra.ofSet μ (hR n).1)=EventMeasureAlgebra.ofSet ν (hR' n).1)) := by
  obtain ⟨R,hRanti,hR,⟨z⟩⟩ := finiteSimplex_positive P hp μ hP hFullP
  obtain ⟨R',hR'anti,hR',⟨z'⟩⟩ := finiteSimplex_positive T hq ν hT hFullT
  have hR₂ : μ (R 2)ᶜ=0 := (measure_congr (rankLevels_ae_eq (hR 2) hP₂).compl).trans hP₂'
  have hR'₂ : ν (R' 2)ᶜ=0 := (measure_congr (rankLevels_ae_eq (hR' 2) hT₂).compl).trans hT₂'
  have hL := conull_finite_rank_of_no_infinite_rank hRanti hR
    (weakCompact_lift_has_no_infinite_rank hp hP hFullP hWeakP hR)
  have hL' := conull_finite_rank_of_no_infinite_rank hR'anti hR'
    (weakCompact_lift_has_no_infinite_rank hq hT hFullT hWeakT hR')
  refine ⟨R,R',hR,hR',hRanti,hR'anti,hL,hL',⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨t,ht⟩
    exact affine_bijection_recovers_finiteRank_invariant hp hq hP hT hFullP hFullT hR hR' hR₂ hR'₂ t ht
  · rintro ⟨φ,hφ⟩
    obtain ⟨t,ht,_⟩ := finiteRank_baseRankIso_induces_affine_lifts hp hq hP hT φ hR hR'
      hFullP hFullT hφ hL hL' z z'
    exact ⟨t,ht⟩
  · rintro ⟨t,ht⟩
    exact isometry_recovers_finiteRank_measured_invariant hp hq hP hT hFullP hFullT hR hR' hR₂ hR'₂ t ht
  · rintro ⟨φ,hm,hφ⟩
    obtain ⟨t,_,ht⟩ := finiteRank_baseRankIso_induces_affine_lifts hp hq hP hT φ hR hR'
      hFullP hFullT hφ hL hL' z z'
    exact ⟨t,ht hm⟩

#print axioms weaklyCompact_lift_classification
end
end InvariantsAndUniversality.MeasureGeometry
