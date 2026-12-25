module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.SubFinite
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
@[expose] public section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace InvariantsAndUniversality.StatisticalExperiments
variable {I : Type*}
private theorem restrict_iInf' {Y : Type*} [MeasurableSpace Y] [Nonempty I]
    (m : I → Measure Y) {S : Set Y} (hS : MeasurableSet S) :
    (⨅ i, m i).restrict S = ⨅ i, (m i).restrict S := by
  rw [← sInf_range, Measure.restrict_sInf_eq_sInf_restrict (range_nonempty m) hS,
    ← range_comp', sInf_range]
private theorem restrict_iInf_eq_at_min {Y : Type*} [MeasurableSpace Y] [Nonempty I]
    (m : I → Measure Y) {S : Set Y} (hS : MeasurableSet S) (i : I)
    (hmin : ∀ j, (m i).restrict S ≤ (m j).restrict S) :
    (⨅ j, m j).restrict S = (m i).restrict S := by
  rw [restrict_iInf' m hS]
  exact le_antisymm (iInf_le _ i) (le_iInf hmin)
end InvariantsAndUniversality.StatisticalExperiments
namespace InvariantsAndUniversality.StatisticalExperiments

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Height of the interval on which the upper level set is exactly A.
Only nonempty cells are used. -/
noncomputable def layerIntensity (f : I → ℝ≥0∞) (A : Finset I) : ℝ≥0∞ :=
  A.inf f - (Finset.univ \ A).sup f

/-- Nonempty supersets of a prescribed nonempty state set B, on the full finite state universe. -/
def upperMasks (B : Finset I) : Finset (Finset I) :=
  (Finset.univ.powerset).filter (fun A => B ⊆ A)

private theorem mem_upperMasks (A B : Finset I) : A ∈ upperMasks B ↔ B ⊆ A := by
  simp [upperMasks]

private noncomputable def positiveSupport (f : I → ℝ≥0∞) : Finset I :=
  Finset.univ.filter fun i => 0 < f i

omit [DecidableEq I] in
private theorem mem_positiveSupport (f : I → ℝ≥0∞) (i : I) :
    i ∈ positiveSupport f ↔ 0 < f i := by
  simp [positiveSupport]

omit [DecidableEq I] in
private theorem eq_zero_outside_pos {f : I → ℝ≥0∞} {i : I} (hi : i ∉ positiveSupport f) :
    f i = 0 :=
  nonpos_iff_eq_zero.mp (not_lt.mp (fun h => hi ((mem_positiveSupport f i).mpr h)))

omit [Fintype I] [DecidableEq I] in
private theorem inf_eq_zero_of_zero {f : I → ℝ≥0∞} {A : Finset I} {i : I}
    (hi : i ∈ A) (h0 : f i = 0) : A.inf f = 0 :=
  nonpos_iff_eq_zero.mp ((Finset.inf_le hi).trans_eq h0)

omit [Fintype I] [DecidableEq I] in
private theorem inf_tsub (A : Finset I) (hA : A.Nonempty) (f : I → ℝ≥0∞) (c : ℝ≥0∞) :
    A.inf (fun i => f i - c) = A.inf f - c := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf A hA f
  apply le_antisymm
  · rw [heq]
    exact Finset.inf_le hi
  · exact Finset.le_inf (fun j hj => tsub_le_tsub_right (Finset.inf_le hj) c)

omit [Fintype I] [DecidableEq I] in
private theorem sup_tsub (A : Finset I) (f : I → ℝ≥0∞) (c : ℝ≥0∞) :
    A.sup (fun i => f i - c) = A.sup f - c := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup A hA f
  apply le_antisymm
  · exact Finset.sup_le (fun j hj => tsub_le_tsub_right (Finset.le_sup hj) c)
  · rw [heq]
    exact Finset.le_sup (f := fun j => f j - c) hi

private theorem sub_shift {a b c : ℝ≥0∞} (ha : c ≤ a) (hb : c ≤ b) (hc : c ≠ ∞) :
    (a - c) - (b - c) = a - b := by
  calc
    _ = ((a - c) + c) - ((b - c) + c) := (ENNReal.add_sub_add_eq_sub_right hc).symm
    _ = _ := by rw [tsub_add_cancel_of_le ha, tsub_add_cancel_of_le hb]

/-- Remove the bottom positive layer. Every other pattern keeps its height. -/
private theorem layer_sub_bottom (f : I → ℝ≥0∞) (hf : ∀ i, f i ≠ ∞)
    (hU : (positiveSupport f).Nonempty) (A : Finset I) (hA : A.Nonempty) :
    let U := positiveSupport f
    let m := U.inf f
    layerIntensity f A = layerIntensity (fun i => f i - m) A + if A = U then m else 0 := by
  let U := positiveSupport f
  let m := U.inf f
  let g : I → ℝ≥0∞ := fun i => f i - m
  change layerIntensity f A = layerIntensity g A + if A = U then m else 0
  obtain ⟨u, hu, hm⟩ := Finset.exists_mem_eq_inf U hU f
  have hmFin : m ≠ ∞ := hm.trans_ne (hf u)
  by_cases hAU : A = U
  · subst A
    have hmax : (Finset.univ \ U).sup f = 0 := by
      apply nonpos_iff_eq_zero.mp
      exact Finset.sup_le (fun i hi => (eq_zero_outside_pos (Finset.mem_sdiff.mp hi).2).le)
    have hminG : U.inf g = 0 := by
      change U.inf (fun i => f i - m) = 0
      rw [inf_tsub _ hU, tsub_self]
    simp only [layerIntensity, hmax, tsub_zero, hminG, zero_tsub, ite_true, zero_add]
    rfl
  · rw [ite_eq_right hAU, add_zero]
    by_cases hAUs : A ⊆ U
    · obtain ⟨i, hi, hiA⟩ := (Finset.ssubset_iff_of_subset hAUs).mp
        (Finset.ssubset_iff_subset_ne.mpr ⟨hAUs, hAU⟩)
      have hAmin : m ≤ A.inf f := Finset.le_inf fun j hj => Finset.inf_le (hAUs hj)
      have hAmax : m ≤ (Finset.univ \ A).sup f :=
        (Finset.inf_le hi).trans (Finset.le_sup (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiA⟩))
      simp only [layerIntensity, g, inf_tsub _ hA, sup_tsub, sub_shift hAmin hAmax hmFin]
    · obtain ⟨i, hi, hiU⟩ := Finset.not_subset.mp hAUs
      have h0 : f i = 0 := eq_zero_outside_pos hiU
      have hg0 : g i = 0 := by simp [g, h0]
      simp only [layerIntensity, inf_eq_zero_of_zero hi h0, inf_eq_zero_of_zero hi hg0, zero_tsub]

/-- Exact finite layer-cake identity, proved by stripping the bottom layer.
Every finite nonempty meet is the sum of the heights of its containing masks. -/
theorem sum_layerIntensity_eq_inf (f : I → ℝ≥0∞) (hf : ∀ i, f i ≠ ∞)
    (B : Finset I) (hB : B.Nonempty) :
    ∑ A ∈ upperMasks B, layerIntensity f A = B.inf f := by
  classical
  let U := positiveSupport f
  by_cases hU : U.Nonempty
  · let m := U.inf f
    let g : I → ℝ≥0∞ := fun i => f i - m
    obtain ⟨u, hu, hm⟩ := Finset.exists_mem_eq_inf U hU f
    have hs : positiveSupport g ⊂ U := by
      have hsub : positiveSupport g ⊆ U := by
        intro i hi
        exact (mem_positiveSupport f i).mpr
          ((mem_positiveSupport g i).mp hi |>.trans_le tsub_le_self)
      refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨u, hu, ?_⟩
      have hzero : g u = 0 := by simp [g, show m = f u from hm]
      simp [mem_positiveSupport, hzero]
    have hrec := sum_layerIntensity_eq_inf g (fun i => ENNReal.sub_ne_top (hf i)) B hB
    have hpoint : ∀ A ∈ upperMasks B,
        layerIntensity f A = layerIntensity g A + (if A = U then m else 0) := by
      intro A hA
      exact layer_sub_bottom f hf hU A (hB.mono ((mem_upperMasks A B).mp hA))
    rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, hrec,
      Finset.sum_ite_eq' _ U (fun _ => m), inf_tsub _ hB]
    by_cases hBU : B ⊆ U
    · rw [ite_eq_left ((mem_upperMasks U B).mpr hBU), tsub_add_cancel_of_le]
      exact Finset.le_inf (fun i hi => Finset.inf_le (hBU hi))
    · rw [ite_eq_right (fun h => hBU ((mem_upperMasks U B).mp h)), add_zero]
      obtain ⟨i, hi, hiU⟩ := Finset.not_subset.mp hBU
      rw [inf_eq_zero_of_zero hi (eq_zero_outside_pos hiU), zero_tsub]
  · have hz (i : I) : f i = 0 := eq_zero_outside_pos (fun hi => hU ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hB
    rw [inf_eq_zero_of_zero hi (hz i)]
    exact Finset.sum_eq_zero (fun A hA => by
      simp only [layerIntensity, inf_eq_zero_of_zero ((mem_upperMasks A B).mp hA hi) (hz i), zero_tsub])
termination_by (positiveSupport f).card
decreasing_by exact Finset.card_lt_card hs

section MeasureLayers

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype I] [DecidableEq I] in
private theorem measurable_finset_inf_enn (f : I → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (A : Finset I) : Measurable (fun x => A.inf (fun i => f i x)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi hA =>
    have heq : (fun x => (insert i A).inf (fun j => f j x)) =
        (f i ⊓ (fun x => A.inf (fun j => f j x))) := by funext x; rw [Finset.inf_insert]; rfl
    rw [heq]
    exact (hf i).inf hA

omit [Fintype I] [DecidableEq I] in
private theorem measurable_finset_sup_enn (f : I → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (A : Finset I) : Measurable (fun x => A.sup (fun i => f i x)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi hA =>
    have heq : (fun x => (insert i A).sup (fun j => f j x)) =
        (f i ⊔ (fun x => A.sup (fun j => f j x))) := by funext x; rw [Finset.sup_insert]; rfl
    rw [heq]
    exact (hf i).sup hA

private theorem measurable_layerIntensity (f : I → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (A : Finset I) : Measurable (fun x => layerIntensity (fun i => f i x) A) :=
  (measurable_finset_inf_enn f hf A).sub (measurable_finset_sup_enn f hf (Finset.univ \ A))

omit [Fintype I] [DecidableEq I] in
private theorem iInf_withDensity {J : Type*} [Fintype J] [Nonempty J]
    (ν : Measure Ω) (f : J → Ω → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) :
    (⨅ j, ν.withDensity (f j)) = ν.withDensity (fun x => ⨅ j, f j x) := by
  classical
  let E : J → Set Ω := fun i => ⋂ j, {x | f i x ≤ f j x}
  have hE (i : J) : MeasurableSet (E i) :=
    MeasurableSet.iInter (fun j => measurableSet_le (hf i) (hf j))
  have hcover : ⋃ i, E i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j => f j x) Finset.univ_nonempty
    exact mem_iUnion.mpr ⟨i, mem_iInter.mpr (fun j => hi j (Finset.mem_univ _))⟩
  have hmin (i j : J) : (ν.withDensity (f i)).restrict (E i) ≤ (ν.withDensity (f j)).restrict (E i) := by
    rw [restrict_withDensity (hE i), restrict_withDensity (hE i)]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := ν) (hE i)] with x hx
    exact mem_iInter.mp hx j
  apply Measure.ext_of_iUnion_eq_univ hcover
  intro i
  rw [restrict_iInf_eq_at_min _ (hE i) i (hmin i),
    restrict_withDensity (hE i), restrict_withDensity (hE i)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := ν) (hE i)] with x hx
  exact le_antisymm (le_iInf (mem_iInter.mp hx)) (iInf_le _ i)

omit [Fintype I] [DecidableEq I] in
noncomputable def clippedDensity (Q : I → Measure Ω) (i : I) (x : Ω) : ℝ≥0∞ :=
  (Q i).rnDeriv (Measure.sum Q) x ⊓ 1

omit [Fintype I] [DecidableEq I] in
private theorem measurable_clippedDensity (Q : I → Measure Ω) (i : I) :
    Measurable (clippedDensity Q i) := (Measure.measurable_rnDeriv _ _).inf measurable_const

omit [DecidableEq I] in
private theorem withDensity_clippedDensity (Q : I → Measure Ω) [∀ i, IsFiniteMeasure (Q i)]
    (i : I) : (Measure.sum Q).withDensity (clippedDensity Q i) = Q i := by
  have hle := Measure.le_sum Q i
  calc
    _ = (Measure.sum Q).withDensity ((Q i).rnDeriv (Measure.sum Q)) := by
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_le_one_of_le hle] with x hx
      exact inf_eq_left.mpr hx
    _ = _ := Measure.withDensity_rnDeriv_eq _ _ hle.absolutelyContinuous

/-- The positive pattern measure before discarding the original observation. -/
noncomputable def thresholdFragment (Q : I → Measure Ω) (A : Finset I) : Measure Ω :=
  (Measure.sum Q).withDensity (fun x => layerIntensity (fun i => clippedDensity Q i x) A)

/-- The actual many-way meet is recovered by summing all containing fragments. -/
theorem sum_thresholdFragment_eq_meet (Q : I → Measure Ω) [∀ i, IsFiniteMeasure (Q i)]
    (B : Finset I) (hB : B.Nonempty) :
    ∑ A ∈ upperMasks B, thresholdFragment Q A = ⨅ i : B, Q i := by
  classical
  let ν := Measure.sum Q
  let f := clippedDensity Q
  let : Nonempty B := hB.to_subtype
  have hmeas (A : Finset I) : Measurable (fun x => layerIntensity (fun i => f i x) A) :=
    measurable_layerIntensity f (measurable_clippedDensity Q) A
  have hpoint (x : Ω) : B.inf (fun i => f i x) = ⨅ i : B, f i x :=
    le_antisymm (le_iInf (fun i => Finset.inf_le i.2)) (Finset.le_inf (fun i hi => iInf_le (fun j : B => f j x) ⟨i, hi⟩))
  calc
    _ = ν.withDensity (fun x => ∑ A ∈ upperMasks B, layerIntensity (fun i => f i x) A) := by
      ext1 C hC
      simp only [Measure.finsetSum_apply, thresholdFragment, withDensity_apply _ hC]
      exact (lintegral_finsetSum (upperMasks B) (fun A _ => hmeas A)).symm
    _ = ν.withDensity (fun x => B.inf (fun i => f i x)) := by
      apply congrArg (Measure.withDensity ν)
      funext x
      refine sum_layerIntensity_eq_inf (fun i => f i x) (fun i => ?_) B hB
      exact ne_top_of_le_ne_top ENNReal.one_ne_top inf_le_right
    _ = ν.withDensity (fun x => ⨅ i : B, f i x) := congrArg (Measure.withDensity ν) (funext hpoint)
    _ = ⨅ i : B, ν.withDensity (f i) :=
      (iInf_withDensity ν (fun i : B => f i) (fun i => measurable_clippedDensity Q i)).symm
    _ = ⨅ i : B, Q i := congrArg iInf (funext fun i => withDensity_clippedDensity Q i)

end MeasureLayers


end InvariantsAndUniversality.StatisticalExperiments

namespace InvariantsAndUniversality.StatisticalExperiments

section Profile

variable {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype I] [DecidableEq I]

/-- The total mass ascribed to a single present state by a nonempty pattern. -/
noncomputable def thresholdWeight (Q : I → Measure Ω) (A : Finset I) : ℝ≥0∞ :=
  thresholdFragment Q A univ

theorem thresholdFragment_le (Q : I → Measure Ω) [∀ i, IsFiniteMeasure (Q i)]
    {A : Finset I} {i : I} (hi : i ∈ A) : thresholdFragment Q A ≤ Q i := by
  have hpoint (x : Ω) :
      layerIntensity (fun j => clippedDensity Q j x) A ≤ clippedDensity Q i x :=
    (tsub_le_self : A.inf (fun j => clippedDensity Q j x) -
      (Finset.univ \ A).sup (fun j => clippedDensity Q j x) ≤ A.inf (fun j => clippedDensity Q j x)).trans
      (Finset.inf_le hi)
  exact (withDensity_mono (μ := Measure.sum Q) (Filter.Eventually.of_forall hpoint)).trans_eq
    (withDensity_clippedDensity Q i)
theorem sum_thresholdWeights_eq_meet_mass (Q : I → Measure Ω) [∀ i, IsFiniteMeasure (Q i)]
    (B : Finset I) (hB : B.Nonempty) :
    ∑ A ∈ upperMasks B, thresholdWeight Q A = (⨅ i : B, Q i) univ := by
  rw [← sum_thresholdFragment_eq_meet Q B hB, Measure.finsetSum_apply]
  rfl
end Profile
end InvariantsAndUniversality.StatisticalExperiments

namespace InvariantsAndUniversality.StatisticalExperiments

section RectangleMask

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]

/-- Positive layers of incomparable masks cannot share an observation. -/
theorem thresholdFragment_singular_of_incomparable (Q : I → Measure Ω)
    {A B : Finset I} (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) :
    thresholdFragment Q A ⟂ₘ thresholdFragment Q B := by
  classical
  obtain ⟨i, hiA, hiB⟩ := Finset.not_subset.mp hAB
  obtain ⟨j, hjB, hjA⟩ := Finset.not_subset.mp hBA
  let ν := Measure.sum Q
  let f := clippedDensity Q
  let S : Set Ω := {x | f i x ≤ f j x}
  have hf (k : I) : Measurable (f k) := (Measure.measurable_rnDeriv _ _).inf measurable_const
  have hS : MeasurableSet S := measurableSet_le (hf i) (hf j)
  have hA0 (x : Ω) (hx : x ∈ S) : layerIntensity (fun k => f k x) A = 0 := by
    apply tsub_eq_zero_of_le
    exact ((Finset.inf_le hiA).trans hx).trans
      (Finset.le_sup (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjA⟩))
  have hB0 (x : Ω) (hx : x ∈ Sᶜ) : layerIntensity (fun k => f k x) B = 0 := by
    apply tsub_eq_zero_of_le
    have hj : f j x ≤ f i x := le_of_lt (lt_of_not_ge hx)
    exact ((Finset.inf_le hjB).trans hj).trans
      (Finset.le_sup (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiB⟩))
  refine ⟨S, hS, ?_, ?_⟩
  · change ν.withDensity (fun x => layerIntensity (fun k => f k x) A) S = 0
    rw [withDensity_apply _ hS]
    have hz : (fun x => layerIntensity (fun k => f k x) A) =ᵐ[ν.restrict S] (0 : Ω → ℝ≥0∞) := by
      filter_upwards [ae_restrict_mem (μ := ν) hS] with x hx
      exact hA0 x hx
    rw [lintegral_congr_ae hz]
    simp
  · change ν.withDensity (fun x => layerIntensity (fun k => f k x) B) Sᶜ = 0
    rw [withDensity_apply _ hS.compl]
    have hz : (fun x => layerIntensity (fun k => f k x) B) =ᵐ[ν.restrict Sᶜ] (0 : Ω → ℝ≥0∞) := by
      filter_upwards [ae_restrict_mem (μ := ν) hS.compl] with x hx
      exact hB0 x hx
    rw [lintegral_congr_ae hz]
    simp

omit [Fintype I] in
/-- The middle bit is not between the two endpoint bits. -/
def BadTriangleMask (p m q : I) (A : Finset I) : Prop :=
  (p ∈ A ∧ q ∈ A ∧ m ∉ A) ∨ (p ∉ A ∧ q ∉ A ∧ m ∈ A)

omit [Fintype I] in
instance (p m q : I) (A : Finset I) : Decidable (BadTriangleMask p m q A) := by
  unfold BadTriangleMask
  infer_instance

omit [Fintype I] [DecidableEq I] in
/-- Equality in the triangle inequality phrased in overlap masses.
For equal total masses this is exactly geodesic betweenness in half-TV. -/
def OverlapBetween (a b c : Measure Ω) : Prop :=
  b univ + (a ⊓ c) univ = (a ⊓ b) univ + (b ⊓ c) univ

omit [Fintype I] [DecidableEq I] in
private theorem singleton_index_meet (Q : I → Measure Ω) (i : I) :
    (⨅ k : ({i} : Finset I), Q k) = Q i := by
  apply le_antisymm (iInf_le (fun k : ({i} : Finset I) => Q k) ⟨i, Finset.mem_singleton_self i⟩)
  apply le_iInf
  intro k
  rw [Finset.mem_singleton.mp k.2]

omit [Fintype I] in
private theorem pair_index_meet (Q : I → Measure Ω) (i j : I) :
    (⨅ k : ({i,j} : Finset I), Q k) = Q i ⊓ Q j := by
  apply le_antisymm
  · exact le_inf (iInf_le (fun k : ({i,j} : Finset I) => Q k) ⟨i, by simp⟩)
      (iInf_le (fun k : ({i,j} : Finset I) => Q k) ⟨j, by simp⟩)
  · apply le_iInf
    intro k
    rcases Finset.mem_insert.mp k.2 with h | h
    · rw [h]
      exact inf_le_left
    · rw [Finset.mem_singleton.mp h]
      exact inf_le_right

private theorem triangle_weight_eq (Q : I → Measure Ω) [∀ i, IsFiniteMeasure (Q i)] (p m q : I) :
    let W := thresholdWeight Q
    let all := (Finset.univ : Finset I).powerset
    Q m univ + (Q p ⊓ Q q) univ =
      (Q p ⊓ Q m) univ + (Q m ⊓ Q q) univ +
        ∑ A ∈ all.filter (BadTriangleMask p m q), W A := by
  classical
  let W := thresholdWeight Q
  let all := (Finset.univ : Finset I).powerset
  have h1 : Q m univ = ∑ A ∈ all, if m ∈ A then W A else 0 := by
    rw [← singleton_index_meet Q m, ← sum_thresholdWeights_eq_meet_mass Q {m} ⟨m, by simp⟩]
    simp only [W, all, upperMasks, Finset.sum_filter, Finset.singleton_subset_iff]
  have h2 (i j : I) : (Q i ⊓ Q j) univ =
      ∑ A ∈ all, if i ∈ A ∧ j ∈ A then W A else 0 := by
    rw [← pair_index_meet Q i j, ← sum_thresholdWeights_eq_meet_mass Q {i,j} ⟨i, by simp⟩]
    simp only [W, all, upperMasks, Finset.sum_filter, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
  change Q m univ + (Q p ⊓ Q q) univ =
    (Q p ⊓ Q m) univ + (Q m ⊓ Q q) univ + ∑ A ∈ all.filter (BadTriangleMask p m q), W A
  rw [h1, h2, h2, h2, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hp : p ∈ A <;> by_cases hm : m ∈ A <;> by_cases hq : q ∈ A <;>
    simp [BadTriangleMask, hp, hm, hq]

/-- A saturated triangle kills every mask which violates scalar betweenness. -/
theorem thresholdFragment_eq_zero_of_between (Q : I → Measure Ω) [∀ i, IsFiniteMeasure (Q i)]
    {p m q : I} (h : OverlapBetween (Q p) (Q m) (Q q)) {A : Finset I} (hA : BadTriangleMask p m q A) :
    thresholdFragment Q A = 0 := by
  classical
  let W := thresholdWeight Q
  let all := (Finset.univ : Finset I).powerset
  let bad := all.filter (BadTriangleMask p m q)
  have hfin (i j : I) : (Q i ⊓ Q j) univ ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top (Q i) univ) ((inf_le_left : Q i ⊓ Q j ≤ Q i) univ)
  have hfin' : (Q p ⊓ Q m) univ + (Q m ⊓ Q q) univ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hfin p m, hfin m q⟩
  have hs := triangle_weight_eq Q p m q
  rw [show Q m univ + (Q p ⊓ Q q) univ =
    (Q p ⊓ Q m) univ + (Q m ⊓ Q q) univ from h] at hs
  change (Q p ⊓ Q m) univ + (Q m ⊓ Q q) univ =
    (Q p ⊓ Q m) univ + (Q m ⊓ Q q) univ + ∑ B ∈ bad, W B at hs
  have hz : (∑ B ∈ bad, W B) = 0 := (ENNReal.add_right_inj hfin').mp (by rw [add_zero]; exact hs.symm)
  have hmem : A ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hA⟩
  exact Measure.measure_univ_eq_zero.mp
    (nonpos_iff_eq_zero.mp ((Finset.single_le_sum (fun _ _ => zero_le) hmem).trans_eq hz))

end RectangleMask

#print axioms thresholdFragment_singular_of_incomparable
#print axioms thresholdFragment_eq_zero_of_between
end InvariantsAndUniversality.StatisticalExperiments


namespace InvariantsAndUniversality.StatisticalExperiments

section RectangularCuts

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Above its common bottom layer a metric rectangle admits precisely its
four edge patterns. The first pair are the two parallel cuts separating
one coordinate, the second pair separate the other. -/
def rectangleMasks : Finset (Finset (Fin 4)) :=
  {Finset.univ, {0,2}, {1,3}, {0,1}, {2,3}}

private theorem admissible_rectangle_mask : ∀ A : Finset (Fin 4), A.Nonempty →
    ¬ BadTriangleMask 0 1 3 A → ¬ BadTriangleMask 0 2 3 A →
    ¬ BadTriangleMask 1 0 2 A → ¬ BadTriangleMask 1 3 2 A →
    A ∈ rectangleMasks := by decide

private theorem rectangle_at_0 :
    (upperMasks ({0} : Finset (Fin 4))).filter (fun A => A ∈ rectangleMasks) =
      {Finset.univ, {0,2}, {0,1}} := by decide
private theorem rectangle_at_1 :
    (upperMasks ({1} : Finset (Fin 4))).filter (fun A => A ∈ rectangleMasks) =
      {Finset.univ, {1,3}, {0,1}} := by decide
private theorem rectangle_at_2 :
    (upperMasks ({2} : Finset (Fin 4))).filter (fun A => A ∈ rectangleMasks) =
      {Finset.univ, {0,2}, {2,3}} := by decide
private theorem rectangle_at_3 :
    (upperMasks ({3} : Finset (Fin 4))).filter (fun A => A ∈ rectangleMasks) =
      {Finset.univ, {1,3}, {2,3}} := by decide

/-- The measurable measure decomposition underlying the unmarked metric
rectangle: a common layer and four mutually singular edge fragments. -/
theorem metricRectangle_edge_decomposition
    (Q : Fin 4 → Measure Ω) [∀ i, IsFiniteMeasure (Q i)]
    (h0 : OverlapBetween (Q 0) (Q 1) (Q 3))
    (h1 : OverlapBetween (Q 0) (Q 2) (Q 3))
    (h2 : OverlapBetween (Q 1) (Q 0) (Q 2))
    (h3 : OverlapBetween (Q 1) (Q 3) (Q 2)) :
    let Z := thresholdFragment Q Finset.univ
    let X₀ := thresholdFragment Q {0,2}
    let X₁ := thresholdFragment Q {1,3}
    let Y₀ := thresholdFragment Q {0,1}
    let Y₁ := thresholdFragment Q {2,3}
    Q 0 = Z + X₀ + Y₀ ∧ Q 1 = Z + X₁ + Y₀ ∧
    Q 2 = Z + X₀ + Y₁ ∧ Q 3 = Z + X₁ + Y₁ ∧
    X₀ ⟂ₘ X₁ ∧ Y₀ ⟂ₘ Y₁ ∧ (X₀ + X₁) ⟂ₘ (Y₀ + Y₁) := by
  classical
  have hZ (A : Finset (Fin 4)) (hA : A.Nonempty) (hnot : A ∉ rectangleMasks) :
      thresholdFragment Q A = 0 := by
    by_contra! hne
    exact hnot (admissible_rectangle_mask A hA
      (fun h => hne (thresholdFragment_eq_zero_of_between Q h0 h))
      (fun h => hne (thresholdFragment_eq_zero_of_between Q h1 h))
      (fun h => hne (thresholdFragment_eq_zero_of_between Q h2 h))
      (fun h => hne (thresholdFragment_eq_zero_of_between Q h3 h)))
  have hq (i : Fin 4) : Q i =
      ∑ A ∈ (upperMasks ({i} : Finset (Fin 4))).filter (fun A => A ∈ rectangleMasks), thresholdFragment Q A := by
    rw [← singleton_index_meet Q i, ← sum_thresholdFragment_eq_meet Q {i} ⟨i, by simp⟩]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro A hA hn
    exact hZ A ⟨i, by simpa [upperMasks] using hA⟩ (fun h => hn (Finset.mem_filter.mpr ⟨hA, h⟩))
  have s {A B : Finset (Fin 4)} (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) :
      thresholdFragment Q A ⟂ₘ thresholdFragment Q B :=
    thresholdFragment_singular_of_incomparable Q hAB hBA
  refine ⟨?_, ?_, ?_, ?_, s (by decide) (by decide), s (by decide) (by decide), ?_⟩
  · rw [hq 0, rectangle_at_0]
    rw [Finset.sum_insert (by decide : (Finset.univ : Finset (Fin 4)) ∉ ({{0,2}, {0,1}} : Finset (Finset (Fin 4)))),
      Finset.sum_insert (by decide : ({0,2} : Finset (Fin 4)) ∉ ({{0,1}} : Finset (Finset (Fin 4)))), Finset.sum_singleton]
    ac_rfl
  · rw [hq 1, rectangle_at_1]
    rw [Finset.sum_insert (by decide : (Finset.univ : Finset (Fin 4)) ∉ ({{1,3}, {0,1}} : Finset (Finset (Fin 4)))),
      Finset.sum_insert (by decide : ({1,3} : Finset (Fin 4)) ∉ ({{0,1}} : Finset (Finset (Fin 4)))), Finset.sum_singleton]
    ac_rfl
  · rw [hq 2, rectangle_at_2]
    rw [Finset.sum_insert (by decide : (Finset.univ : Finset (Fin 4)) ∉ ({{0,2}, {2,3}} : Finset (Finset (Fin 4)))),
      Finset.sum_insert (by decide : ({0,2} : Finset (Fin 4)) ∉ ({{2,3}} : Finset (Finset (Fin 4)))), Finset.sum_singleton]
    ac_rfl
  · rw [hq 3, rectangle_at_3]
    rw [Finset.sum_insert (by decide : (Finset.univ : Finset (Fin 4)) ∉ ({{1,3}, {2,3}} : Finset (Finset (Fin 4)))),
      Finset.sum_insert (by decide : ({1,3} : Finset (Fin 4)) ∉ ({{2,3}} : Finset (Finset (Fin 4)))), Finset.sum_singleton]
    ac_rfl
  · exact (s (by decide) (by decide)).add_right (s (by decide) (by decide)) |>.add_left
      ((s (by decide) (by decide)).add_right (s (by decide) (by decide)))

end RectangularCuts

#print axioms metricRectangle_edge_decomposition
end InvariantsAndUniversality.StatisticalExperiments


namespace InvariantsAndUniversality.StatisticalExperiments

section OppositeEdge

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem sub_with_common_singular (W U V : Measure Ω) [IsFiniteMeasure W]
    (h : U ⟂ₘ V) : (W + U) - (W + V) = U := by
  obtain ⟨E, hE, hUE, hVE⟩ := h
  have hUc : U.restrict Eᶜ = U := by
    have hs := Measure.restrict_add_restrict_compl (μ := U) hE
    rwa [Measure.restrict_zero_set hUE, zero_add] at hs
  have hVc : V.restrict Eᶜ = 0 := Measure.restrict_zero_set hVE
  have hRestr : ((W + U) - (W + V)).restrict Eᶜ = U := by
    rw [Measure.restrict_sub_eq_restrict_sub_restrict hE.compl,
      Measure.restrict_add, Measure.restrict_add, hUc, hVc, add_zero, add_comm (W.restrict Eᶜ) U,
      Measure.add_sub_cancel]
  apply le_antisymm
  · apply Measure.sub_le_of_le_add
    calc
      _ ≤ W + U + V := Measure.le_add_right le_rfl
      _ = _ := by ac_rfl
  · exact hRestr.symm.trans_le Measure.restrict_le_self

/-- The two directed differences along one coordinate do not depend
on the other coordinate, and their variation is singular to that of
the adjacent coordinate. This is the unmarked cut-separation step. -/
theorem metricRectangle_cut_separation
    (Q : Fin 4 → Measure Ω) [∀ i, IsFiniteMeasure (Q i)]
    (h0 : OverlapBetween (Q 0) (Q 1) (Q 3))
    (h1 : OverlapBetween (Q 0) (Q 2) (Q 3))
    (h2 : OverlapBetween (Q 1) (Q 0) (Q 2))
    (h3 : OverlapBetween (Q 1) (Q 3) (Q 2)) :
    (Q 0 - Q 1 = Q 2 - Q 3) ∧ (Q 1 - Q 0 = Q 3 - Q 2) ∧
    (Q 0 - Q 2 = Q 1 - Q 3) ∧ (Q 2 - Q 0 = Q 3 - Q 1) ∧
    ((Q 0 - Q 1) + (Q 1 - Q 0)) ⟂ₘ ((Q 0 - Q 2) + (Q 2 - Q 0)) := by
  let Z := thresholdFragment Q Finset.univ
  let X₀ := thresholdFragment Q {0,2}
  let X₁ := thresholdFragment Q {1,3}
  let Y₀ := thresholdFragment Q {0,1}
  let Y₁ := thresholdFragment Q {2,3}
  obtain ⟨e0, e1, e2, e3, hx, hy, hxy⟩ := metricRectangle_edge_decomposition Q h0 h1 h2 h3
  change Q 0 = Z + X₀ + Y₀ at e0
  change Q 1 = Z + X₁ + Y₀ at e1
  change Q 2 = Z + X₀ + Y₁ at e2
  change Q 3 = Z + X₁ + Y₁ at e3
  change X₀ ⟂ₘ X₁ at hx
  change Y₀ ⟂ₘ Y₁ at hy
  change (X₀ + X₁) ⟂ₘ (Y₀ + Y₁) at hxy
  let : IsFiniteMeasure Z := isFiniteMeasure_of_le (Q 0) (thresholdFragment_le Q (Finset.mem_univ 0))
  let : IsFiniteMeasure X₀ := isFiniteMeasure_of_le (Q 0) (thresholdFragment_le Q (by decide : (0 : Fin 4) ∈ ({0,2} : Finset (Fin 4))))
  let : IsFiniteMeasure X₁ := isFiniteMeasure_of_le (Q 1) (thresholdFragment_le Q (by decide : (1 : Fin 4) ∈ ({1,3} : Finset (Fin 4))))
  let : IsFiniteMeasure Y₀ := isFiniteMeasure_of_le (Q 0) (thresholdFragment_le Q (by decide : (0 : Fin 4) ∈ ({0,1} : Finset (Fin 4))))
  let : IsFiniteMeasure Y₁ := isFiniteMeasure_of_le (Q 2) (thresholdFragment_le Q (by decide : (2 : Fin 4) ∈ ({2,3} : Finset (Fin 4))))
  have sub_eq {a b W U V : Measure Ω} [IsFiniteMeasure W] (ha : a = W + U) (hb : b = W + V)
      (h : U ⟂ₘ V) : a - b = U := by
    rw [ha, hb]
    exact sub_with_common_singular W U V h
  have d01 : Q 0 - Q 1 = X₀ := sub_eq
    (show Q 0 = (Z + Y₀) + X₀ by rw [e0]; ac_rfl)
    (show Q 1 = (Z + Y₀) + X₁ by rw [e1]; ac_rfl) hx
  have d10 : Q 1 - Q 0 = X₁ := sub_eq
    (show Q 1 = (Z + Y₀) + X₁ by rw [e1]; ac_rfl)
    (show Q 0 = (Z + Y₀) + X₀ by rw [e0]; ac_rfl) hx.symm
  have d23 : Q 2 - Q 3 = X₀ := sub_eq
    (show Q 2 = (Z + Y₁) + X₀ by rw [e2]; ac_rfl)
    (show Q 3 = (Z + Y₁) + X₁ by rw [e3]; ac_rfl) hx
  have d32 : Q 3 - Q 2 = X₁ := sub_eq
    (show Q 3 = (Z + Y₁) + X₁ by rw [e3]; ac_rfl)
    (show Q 2 = (Z + Y₁) + X₀ by rw [e2]; ac_rfl) hx.symm
  have d02 : Q 0 - Q 2 = Y₀ := sub_eq e0 e2 hy
  have d20 : Q 2 - Q 0 = Y₁ := sub_eq e2 e0 hy.symm
  have d13 : Q 1 - Q 3 = Y₀ := sub_eq e1 e3 hy
  have d31 : Q 3 - Q 1 = Y₁ := sub_eq e3 e1 hy.symm
  exact ⟨d01.trans d23.symm, d10.trans d32.symm, d02.trans d13.symm,
    d20.trans d31.symm, by rw [d01, d10, d02, d20]; exact hxy⟩

end OppositeEdge

#print axioms metricRectangle_cut_separation
end InvariantsAndUniversality.StatisticalExperiments



namespace InvariantsAndUniversality.StatisticalExperiments

section MetricRect

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On any family with fixed finite mass, this is half total variation.
Using the overlap form avoids a choice of signed-measure representation. -/
noncomputable def overlapDistance (a b : Measure Ω) : ℝ :=
  (a univ).toReal - ((a ⊓ b) univ).toReal

theorem overlapBetween_iff_overlapDistance_triangle
    (a b c : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] :
    OverlapBetween a b c ↔
      overlapDistance a c = overlapDistance a b + overlapDistance b c := by
  have hab : (a ⊓ b) univ ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top a univ) ((inf_le_left : a ⊓ b ≤ a) univ)
  have hac : (a ⊓ c) univ ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top a univ) ((inf_le_left : a ⊓ c ≤ a) univ)
  have hbc : (b ⊓ c) univ ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top b univ) ((inf_le_left : b ⊓ c ≤ b) univ)
  have hbm : b univ ≠ ∞ := measure_ne_top b univ
  have hexact := ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨hbm, hac⟩) (ENNReal.add_ne_top.mpr ⟨hab, hbc⟩)
  unfold OverlapBetween overlapDistance
  rw [← hexact, ENNReal.toReal_add hbm hac, ENNReal.toReal_add hab hbc]
  constructor <;> intro h <;> linarith only [h]

/-- Literal diagonal metric conditions imply the unmarked cut relations. -/
theorem metricRectangle_cut_separation_distance
    (Q : Fin 4 → Measure Ω) [∀ i, IsFiniteMeasure (Q i)]
    (h0 : overlapDistance (Q 0) (Q 3) =
      overlapDistance (Q 0) (Q 1) + overlapDistance (Q 1) (Q 3))
    (h1 : overlapDistance (Q 0) (Q 3) =
      overlapDistance (Q 0) (Q 2) + overlapDistance (Q 2) (Q 3))
    (h2 : overlapDistance (Q 1) (Q 2) =
      overlapDistance (Q 1) (Q 0) + overlapDistance (Q 0) (Q 2))
    (h3 : overlapDistance (Q 1) (Q 2) =
      overlapDistance (Q 1) (Q 3) + overlapDistance (Q 3) (Q 2)) :
    (Q 0 - Q 1 = Q 2 - Q 3) ∧ (Q 1 - Q 0 = Q 3 - Q 2) ∧
    (Q 0 - Q 2 = Q 1 - Q 3) ∧ (Q 2 - Q 0 = Q 3 - Q 1) ∧
    ((Q 0 - Q 1) + (Q 1 - Q 0)) ⟂ₘ ((Q 0 - Q 2) + (Q 2 - Q 0)) :=
  metricRectangle_cut_separation Q
    ((overlapBetween_iff_overlapDistance_triangle _ _ _).mpr h0)
    ((overlapBetween_iff_overlapDistance_triangle _ _ _).mpr h1)
    ((overlapBetween_iff_overlapDistance_triangle _ _ _).mpr h2)
    ((overlapBetween_iff_overlapDistance_triangle _ _ _).mpr h3)

end MetricRect

#print axioms metricRectangle_cut_separation_distance
end InvariantsAndUniversality.StatisticalExperiments

open Filter

namespace InvariantsAndUniversality.MeasureGeometry
variable {Ω I : Type*} [MeasurableSpace Ω]

/-- A countable subunion represents the essential union of an arbitrary
family of measurable events relative to one finite test measure. -/
theorem finiteMeasure_countable_essential_cover (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i)) :
    ∃ J : Set I, J.Countable ∧ ∀ i, μ (E i \ ⋃ j : J, E j) = 0 := by
  classical
  let U (J : Set I) := ⋃ j : J, E j
  have U_mono : Monotone U := by
    intro A B h x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨i, h i.2⟩, hi⟩
  let K : Set ℝ≥0∞ := {t | ∃ J : Set I, J.Countable ∧ μ (U J) = t}
  have hK : K.Nonempty := ⟨μ (U ∅), ∅, countable_empty, rfl⟩
  obtain ⟨v, _, ht, hv⟩ := exists_seq_tendsto_sSup hK (OrderTop.bddAbove K)
  choose J hJ hval using hv
  let A : Set I := ⋃ n, J n
  have hA : A.Countable := countable_iUnion hJ
  have hmeas : MeasurableSet (U A) := by
    have : Countable A := hA.to_subtype
    exact MeasurableSet.iUnion (fun i => hE i)
  have hm : μ (U A) = sSup K := by
    have hmem : μ (U A) ∈ K := ⟨A, hA, rfl⟩
    refine le_antisymm (le_sSup hmem) ?_
    apply le_of_tendsto' ht
    intro n
    rw [← hval n]
    apply measure_mono (U_mono ?_)
    exact subset_iUnion J n
  refine ⟨A, hA, fun i => ?_⟩
  have hins : U (insert i A) = E i ∪ U A := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      rcases mem_insert_iff.mp j.2 with hj' | hj'
      · exact Or.inl (hj' ▸ hj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hj'⟩, hj⟩)
    · intro hx
      rcases hx with hi | hu
      · exact mem_iUnion.mpr ⟨⟨i, mem_insert _ _⟩, hi⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hu
        exact mem_iUnion.mpr ⟨⟨j, mem_insert_of_mem _ j.2⟩, hj⟩
  have hle : μ (E i ∪ U A) ≤ μ (U A) := by
    rw [← hins, hm]
    have hmem : μ (U (insert i A)) ∈ K := ⟨insert i A, hA.insert i, rfl⟩
    exact le_sSup hmem
  have heq : (E i ∪ U A) \ U A = E i \ U A := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_union]
    tauto
  rw [← heq, measure_sdiff subset_union_right hmeas.nullMeasurableSet (measure_ne_top μ _)]
  exact tsub_eq_zero_of_le hle

#print axioms finiteMeasure_countable_essential_cover
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {Ω I : Type*} [MeasurableSpace Ω]

private theorem exists_ac_carrier_and_singular_complement (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ E : Set Ω, MeasurableSet E ∧ μ.restrict E ≪ ν ∧ ν Eᶜ = 0 := by
  obtain ⟨E, hE, hμ, hν⟩ := Measure.mutuallySingular_singularPart μ ν
  have hs : μ.singularPart ν = μ.restrict Eᶜ :=
    Measure.singularPart_eq_restrict (by simpa only [compl_compl]) hν
  have hc : μ.restrict E = μ - μ.restrict Eᶜ := by
    calc
      _ = μ.restrict E + μ.restrict Eᶜ - μ.restrict Eᶜ := Measure.add_sub_cancel.symm
      _ = _ := congrArg (fun ρ : Measure Ω => ρ - μ.restrict Eᶜ)
        (Measure.restrict_add_restrict_compl hE)
  refine ⟨E, hE, ?_, hν⟩
  rw [hc, ← hs, Measure.measure_sub_singularPart]
  exact withDensity_absolutelyContinuous _ _

/-- The positive part of the band generated by an arbitrary collection of
finite measures is tested against countably many generators at a time. -/
def CountablyGeneratedAC (G : I → Measure Ω) (α : Measure Ω) : Prop :=
  ∃ J : Set I, J.Countable ∧ α ≪ Measure.sum (fun j : J => G j)

/-- One measurable carrier splits one finite test measure relative to an
arbitrary indexed family. The carrier may depend on the test measure. -/
theorem exists_band_carrier (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃ E : Set Ω, MeasurableSet E ∧ CountablyGeneratedAC G (μ.restrict E) ∧
      ∀ i, μ.restrict Eᶜ ⟂ₘ G i := by
  classical
  choose C hC hAC hnull using (fun i => exists_ac_carrier_and_singular_complement μ (G i))
  obtain ⟨J, hJ, hU⟩ := finiteMeasure_countable_essential_cover μ C hC
  let W := ⋃ j : J, C j
  have : Countable J := hJ.to_subtype
  have hW : MeasurableSet W := MeasurableSet.iUnion (fun j => hC j)
  refine ⟨W, hW, ⟨J, hJ, ?_⟩, ?_⟩
  · intro A hA
    rw [Measure.restrict_apply' hW]
    change μ (A ∩ ⋃ j : J, C j) = 0
    rw [inter_iUnion]
    apply measure_iUnion_null
    intro j
    rw [← Measure.restrict_apply' (hC j)]
    apply hAC j
    exact (Measure.le_sum (fun k : J => G k) j).absolutelyContinuous hA
  · intro i
    refine ⟨C i, hC i, ?_, hnull i⟩
    rw [Measure.restrict_apply' hW.compl]
    exact hU i

#print axioms exists_band_carrier
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {Ω I : Type*} [MeasurableSpace Ω]

theorem CountablyGeneratedAC.mono {G : I → Measure Ω} {α β : Measure Ω}
    (h : CountablyGeneratedAC G β) (hle : α ≤ β) : CountablyGeneratedAC G α := by
  obtain ⟨J, hJ, hj⟩ := h
  exact ⟨J, hJ, hle.absolutelyContinuous.trans hj⟩

theorem CountablyGeneratedAC.generator (G : I → Measure Ω) (i : I) :
    CountablyGeneratedAC G (G i) :=
  ⟨{i}, countable_singleton i,
    (Measure.le_sum (fun j : ({i} : Set I) => G j) ⟨i, mem_singleton i⟩).absolutelyContinuous⟩

theorem CountablyGeneratedAC.add {G : I → Measure Ω} {α β : Measure Ω}
    (hα : CountablyGeneratedAC G α) (hβ : CountablyGeneratedAC G β) :
    CountablyGeneratedAC G (α + β) := by
  obtain ⟨J, hJ, hj⟩ := hα
  obtain ⟨K, hK, hk⟩ := hβ
  refine ⟨J ∪ K, hJ.union hK, Measure.AbsolutelyContinuous.add_left ?_ ?_⟩
  · apply hj.trans
    exact Measure.absolutelyContinuous_sum_left (fun i =>
      (Measure.le_sum (fun j : (J ∪ K : Set I) => G j) ⟨i, Or.inl i.2⟩).absolutelyContinuous)
  · apply hk.trans
    exact Measure.absolutelyContinuous_sum_left (fun i =>
      (Measure.le_sum (fun j : (J ∪ K : Set I) => G j) ⟨i, Or.inr i.2⟩).absolutelyContinuous)

theorem CountablyGeneratedAC.smul {G : I → Measure Ω} {α : Measure Ω}
    (hα : CountablyGeneratedAC G α) (c : ℝ≥0∞) :
    CountablyGeneratedAC G (c • α) := by
  obtain ⟨J, hJ, hj⟩ := hα
  exact ⟨J, hJ, hj.smul_left c⟩

theorem CountablyGeneratedAC.singular_of_each {G : I → Measure Ω} {α β : Measure Ω}
    (hα : CountablyGeneratedAC G α) (h : ∀ i, G i ⟂ₘ β) : α ⟂ₘ β := by
  obtain ⟨J, hJ, hj⟩ := hα
  have : Countable J := hJ.to_subtype
  exact (Measure.MutuallySingular.sum_left.mpr fun j : J => h j).mono_ac hj .rfl

private theorem le_of_le_add_singular {a b c : Measure Ω}
    (hle : a ≤ b + c) (hs : a ⟂ₘ c) : a ≤ b := by
  obtain ⟨E, hE, hA, hC⟩ := hs
  have ha : a.restrict Eᶜ = a := by
    have e := Measure.restrict_add_restrict_compl (μ := a) hE
    rwa [Measure.restrict_zero_set hA, zero_add] at e
  calc
    a = a.restrict Eᶜ := ha.symm
    _ ≤ (b + c).restrict Eᶜ := Measure.restrict_mono_measure hle _
    _ = b.restrict Eᶜ := by rw [Measure.restrict_add, Measure.restrict_zero_set hC, add_zero]
    _ ≤ b := Measure.restrict_le_self

section Projection
variable (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]

/-- A representative of the carrier may depend on the finite test law. -/
noncomputable def bandCarrier (μ : Measure Ω) [IsFiniteMeasure μ] : Set Ω :=
  Classical.choose (exists_band_carrier G μ)

theorem bandCarrier_measurable (μ : Measure Ω) [IsFiniteMeasure μ] :
    MeasurableSet (bandCarrier G μ) :=
  (Classical.choose_spec (exists_band_carrier G μ)).1

/-- Positive band projection realized by restriction on each finite test law. -/
noncomputable def finiteBandPart (μ : Measure Ω) [IsFiniteMeasure μ] : Measure Ω :=
  μ.restrict (bandCarrier G μ)

/-- The complementary projection on the positive cone. -/
noncomputable def finiteBandRest (μ : Measure Ω) [IsFiniteMeasure μ] : Measure Ω :=
  μ.restrict (bandCarrier G μ)ᶜ

theorem finiteBandPart_le (μ : Measure Ω) [IsFiniteMeasure μ] : finiteBandPart G μ ≤ μ :=
  Measure.restrict_le_self

theorem finiteBandRest_le (μ : Measure Ω) [IsFiniteMeasure μ] : finiteBandRest G μ ≤ μ :=
  Measure.restrict_le_self

theorem finiteBandPart_mem (μ : Measure Ω) [IsFiniteMeasure μ] :
    CountablyGeneratedAC G (finiteBandPart G μ) :=
  (Classical.choose_spec (exists_band_carrier G μ)).2.1

theorem finiteBandRest_singular (μ : Measure Ω) [IsFiniteMeasure μ] (i : I) :
    finiteBandRest G μ ⟂ₘ G i :=
  (Classical.choose_spec (exists_band_carrier G μ)).2.2 i

theorem finiteBandPart_add_rest (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart G μ + finiteBandRest G μ = μ :=
  Measure.restrict_add_restrict_compl (bandCarrier_measurable G μ)

theorem finiteBandPart_greatest {μ α : Measure Ω} [IsFiniteMeasure μ]
    (hα : CountablyGeneratedAC G α) (hle : α ≤ μ) : α ≤ finiteBandPart G μ := by
  apply le_of_le_add_singular (hle.trans_eq (finiteBandPart_add_rest G μ).symm)
  exact hα.singular_of_each (fun i => (finiteBandRest_singular G μ i).symm)

theorem finiteBandPart_eq_of_split {μ a b : Measure Ω} [IsFiniteMeasure μ]
    (h : a + b = μ) (ha : CountablyGeneratedAC G a) (hb : ∀ i, b ⟂ₘ G i) :
    finiteBandPart G μ = a := by
  apply le_antisymm
  · exact le_of_le_add_singular ((finiteBandPart_le G μ).trans_eq h.symm)
      ((finiteBandPart_mem G μ).singular_of_each (fun i => (hb i).symm))
  · exact finiteBandPart_greatest G ha ((Measure.le_add_right le_rfl).trans_eq h)

theorem finiteBandRest_eq_of_split {μ a b : Measure Ω} [IsFiniteMeasure μ]
    (h : a + b = μ) (ha : CountablyGeneratedAC G a) (hb : ∀ i, b ⟂ₘ G i) :
    finiteBandRest G μ = b := by
  have hfin : IsFiniteMeasure a := isFiniteMeasure_of_le μ ((Measure.le_add_right le_rfl).trans_eq h)
  have hi := (finiteBandPart_eq_of_split G h ha hb)
  have hs : a + finiteBandRest G μ = a + b := calc
    _ = finiteBandPart G μ + finiteBandRest G μ := by rw [hi]
    _ = μ := finiteBandPart_add_rest G μ
    _ = _ := h.symm
  calc
    finiteBandRest G μ = finiteBandRest G μ + a - a := Measure.add_sub_cancel.symm
    _ = b + a - a := by rw [add_comm (finiteBandRest G μ) a, hs, add_comm a b]
    _ = b := Measure.add_sub_cancel

theorem finiteBandPart_add (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    finiteBandPart G (μ + ν) = finiteBandPart G μ + finiteBandPart G ν := by
  refine finiteBandPart_eq_of_split G ?_ ((finiteBandPart_mem G μ).add (finiteBandPart_mem G ν))
    (fun i => (finiteBandRest_singular G μ i).add_left (finiteBandRest_singular G ν i))
  calc
    _ = (finiteBandPart G μ + finiteBandRest G μ) +
        (finiteBandPart G ν + finiteBandRest G ν) := by ac_rfl
    _ = _ := by rw [finiteBandPart_add_rest, finiteBandPart_add_rest]

theorem finiteBandRest_add (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    finiteBandRest G (μ + ν) = finiteBandRest G μ + finiteBandRest G ν := by
  refine finiteBandRest_eq_of_split G ?_ ((finiteBandPart_mem G μ).add (finiteBandPart_mem G ν))
    (fun i => (finiteBandRest_singular G μ i).add_left (finiteBandRest_singular G ν i))
  calc
    _ = (finiteBandPart G μ + finiteBandRest G μ) +
        (finiteBandPart G ν + finiteBandRest G ν) := by ac_rfl
    _ = _ := by rw [finiteBandPart_add_rest, finiteBandPart_add_rest]

theorem finiteBandPart_restrict (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω) :
    finiteBandPart G (μ.restrict E) = (finiteBandPart G μ).restrict E := by
  refine finiteBandPart_eq_of_split G (b := (finiteBandRest G μ).restrict E) ?_
    ((finiteBandPart_mem G μ).mono Measure.restrict_le_self)
    (fun i => (finiteBandRest_singular G μ i).mono Measure.restrict_le_self le_rfl)
  rw [← Measure.restrict_add, finiteBandPart_add_rest]

theorem finiteBandPart_eq_zero_of_singular (μ : Measure Ω) [IsFiniteMeasure μ]
    (hμ : ∀ i, μ ⟂ₘ G i) : finiteBandPart G μ = 0 := by
  exact finiteBandPart_eq_of_split G (zero_add μ)
    ⟨∅, countable_empty, Measure.AbsolutelyContinuous.zero _⟩ hμ

theorem finiteBandRest_eq_zero_of_mem (μ : Measure Ω) [IsFiniteMeasure μ]
    (hμ : CountablyGeneratedAC G μ) : finiteBandRest G μ = 0 := by
  exact finiteBandRest_eq_of_split G (add_zero μ) hμ (fun _ => Measure.MutuallySingular.zero_left)

theorem finiteBandParts_singular {J : Type*} (H : J → Measure Ω) [∀ j, IsFiniteMeasure (H j)]
    (h : ∀ i j, G i ⟂ₘ H j) (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    finiteBandPart G μ ⟂ₘ finiteBandPart H ν :=
  (finiteBandPart_mem G μ).singular_of_each
    (fun i => ((finiteBandPart_mem H ν).singular_of_each (fun j => (h i j).symm)).symm)

/-- The concrete countable-control predicate is the actual double
disjoint complement on finite positive laws, not an additional hypothesis. -/
theorem countablyGeneratedAC_iff_double_singular (μ : Measure Ω) [IsFiniteMeasure μ] :
    CountablyGeneratedAC G μ ↔
      ∀ ν : Measure Ω, (∀ i, G i ⟂ₘ ν) → μ ⟂ₘ ν := by
  refine ⟨fun hm _ h => hm.singular_of_each h, ?_⟩
  intro h
  have hs := h (finiteBandRest G μ) (fun i => (finiteBandRest_singular G μ i).symm)
  have hz := (Measure.MutuallySingular.self_iff _).mp
    (hs.mono (finiteBandRest_le G μ) le_rfl)
  have heq := finiteBandPart_add_rest G μ
  rw [hz, add_zero] at heq
  exact heq ▸ finiteBandPart_mem G μ

/-- A carrier for a dominating law works simultaneously for every finite
submeasure of that law. There is no universal spatial carrier assumption. -/
theorem finiteBandPart_eq_restrict_of_le {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ν ≤ μ) : finiteBandPart G ν = ν.restrict (bandCarrier G μ) := by
  refine finiteBandPart_eq_of_split G (Measure.restrict_add_restrict_compl (bandCarrier_measurable G μ))
    ((finiteBandPart_mem G μ).mono (Measure.restrict_mono_measure h _)) ?_
  intro i
  exact (finiteBandRest_singular G μ i).mono (Measure.restrict_mono_measure h _) le_rfl

theorem finiteBandRest_eq_restrict_of_le {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ν ≤ μ) : finiteBandRest G ν = ν.restrict (bandCarrier G μ)ᶜ := by
  refine finiteBandRest_eq_of_split G (Measure.restrict_add_restrict_compl (bandCarrier_measurable G μ))
    ((finiteBandPart_mem G μ).mono (Measure.restrict_mono_measure h _)) ?_
  intro i
  exact (finiteBandRest_singular G μ i).mono (Measure.restrict_mono_measure h _) le_rfl

theorem finiteBandPart_sub (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    finiteBandPart G (μ - ν) = finiteBandPart G μ - finiteBandPart G ν := by
  have hμ : μ ≤ μ + ν := Measure.le_add_right le_rfl
  have hν : ν ≤ μ + ν := Measure.le_add_left le_rfl
  rw [finiteBandPart_eq_restrict_of_le G (Measure.sub_le.trans hμ),
    finiteBandPart_eq_restrict_of_le G hμ, finiteBandPart_eq_restrict_of_le G hν]
  exact Measure.restrict_sub_eq_restrict_sub_restrict (bandCarrier_measurable G (μ + ν))

theorem finiteBandRest_sub (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    finiteBandRest G (μ - ν) = finiteBandRest G μ - finiteBandRest G ν := by
  have hμ : μ ≤ μ + ν := Measure.le_add_right le_rfl
  have hν : ν ≤ μ + ν := Measure.le_add_left le_rfl
  rw [finiteBandRest_eq_restrict_of_le G (Measure.sub_le.trans hμ),
    finiteBandRest_eq_restrict_of_le G hμ, finiteBandRest_eq_restrict_of_le G hν]
  exact Measure.restrict_sub_eq_restrict_sub_restrict (bandCarrier_measurable G (μ + ν)).compl

end Projection

#print axioms countablyGeneratedAC_iff_double_singular
#print axioms finiteBandPart_eq_of_split
#print axioms finiteBandPart_add
#print axioms finiteBandPart_restrict
#print axioms finiteBandPart_sub
#print axioms finiteBandParts_singular
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments

variable {Ω I A B : Type*} [MeasurableSpace Ω]

private theorem finiteMeasure_eq_of_sub_eq_zero {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : μ - ν = 0) (h' : ν - μ = 0) : μ = ν := by
  apply le_antisymm
  · simpa using (Measure.sub_le_iff_le_add (ξ := 0)).mp h.le
  · simpa using (Measure.sub_le_iff_le_add (ξ := 0)).mp h'.le

theorem finiteBandPart_eq_of_singular_changes (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ i, μ - ν ⟂ₘ G i) (h' : ∀ i, ν - μ ⟂ₘ G i) :
    finiteBandPart G μ = finiteBandPart G ν := by
  have : IsFiniteMeasure (finiteBandPart G μ) := isFiniteMeasure_of_le μ (finiteBandPart_le G μ)
  have : IsFiniteMeasure (finiteBandPart G ν) := isFiniteMeasure_of_le ν (finiteBandPart_le G ν)
  apply finiteMeasure_eq_of_sub_eq_zero
  · rw [← finiteBandPart_sub]
    exact finiteBandPart_eq_zero_of_singular G _ h
  · rw [← finiteBandPart_sub]
    exact finiteBandPart_eq_zero_of_singular G _ h'

theorem finiteBandRest_eq_of_generated_changes (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : CountablyGeneratedAC G (μ - ν)) (h' : CountablyGeneratedAC G (ν - μ)) :
    finiteBandRest G μ = finiteBandRest G ν := by
  have : IsFiniteMeasure (finiteBandRest G μ) := isFiniteMeasure_of_le μ (finiteBandRest_le G μ)
  have : IsFiniteMeasure (finiteBandRest G ν) := isFiniteMeasure_of_le ν (finiteBandRest_le G ν)
  apply finiteMeasure_eq_of_sub_eq_zero
  · rw [← finiteBandRest_sub]
    exact finiteBandRest_eq_zero_of_mem G _ h
  · rw [← finiteBandRest_sub]
    exact finiteBandRest_eq_zero_of_mem G _ h'

/-- Four point cloud indexed as the two binary coordinates. -/
private def corners (Q : A → B → Measure Ω) (x x' : A) (y y' : B) (i : Fin 4) : Measure Ω :=
  if i = 0 then Q x y else if i = 1 then Q x' y else if i = 2 then Q x y' else Q x' y'

/-- The exact two-diagonal, four-geodesic condition on every rectangle. -/
def EveryRectangleMetric (Q : A → B → Measure Ω) : Prop :=
  ∀ x x' y y',
    (overlapDistance (Q x y) (Q x' y') = overlapDistance (Q x y) (Q x' y) + overlapDistance (Q x' y) (Q x' y')) ∧
    (overlapDistance (Q x y) (Q x' y') = overlapDistance (Q x y) (Q x y') + overlapDistance (Q x y') (Q x' y')) ∧
    (overlapDistance (Q x' y) (Q x y') = overlapDistance (Q x' y) (Q x y) + overlapDistance (Q x y) (Q x y')) ∧
    (overlapDistance (Q x' y) (Q x y') = overlapDistance (Q x' y) (Q x' y') + overlapDistance (Q x' y') (Q x y'))

noncomputable def leftChanges (Q : A → B → Measure Ω) (i : A × A × B) : Measure Ω :=
  Q i.1 i.2.2 - Q i.2.1 i.2.2

noncomputable def rightChanges (Q : A → B → Measure Ω) (j : A × B × B) : Measure Ω :=
  Q j.1 j.2.1 - Q j.1 j.2.2

instance (Q : A → B → Measure Ω) [∀ x y, IsFiniteMeasure (Q x y)] (i : A × A × B) :
    IsFiniteMeasure (leftChanges Q i) := by unfold leftChanges; infer_instance

instance (Q : A → B → Measure Ω) [∀ x y, IsFiniteMeasure (Q x y)] (j : A × B × B) :
    IsFiniteMeasure (rightChanges Q j) := by unfold rightChanges; infer_instance

private theorem rectangle_changes (Q : A → B → Measure Ω) [∀ x y, IsFiniteMeasure (Q x y)]
    (h : EveryRectangleMetric Q) (x x' : A) (y y' : B) :
    leftChanges Q (x, x', y) = leftChanges Q (x, x', y') ∧
    rightChanges Q (x, y, y') = rightChanges Q (x', y, y') ∧
    leftChanges Q (x, x', y) ⟂ₘ rightChanges Q (x, y, y') := by
  let C := corners Q x x' y y'
  have : ∀ i, IsFiniteMeasure (C i) := fun i => by
    dsimp only [C, corners]
    split_ifs <;> infer_instance
  obtain ⟨h0, h1, h2, h3⟩ := h x x' y y'
  obtain ⟨e0, e1, e2, e3, es⟩ := metricRectangle_cut_separation_distance C
    (by simpa [C, corners]) (by simpa [C, corners]) (by simpa [C, corners]) (by simpa [C, corners])
  refine ⟨?_, ?_, ?_⟩
  · simpa [C, corners, leftChanges] using e0
  · simpa [C, corners, rightChanges] using e2
  · have z := es.mono (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl)
    simpa [C, corners, leftChanges, rightChanges] using z

theorem leftChanges_singular_rightChanges (Q : A → B → Measure Ω)
    [∀ x y, IsFiniteMeasure (Q x y)] (h : EveryRectangleMetric Q) :
    ∀ i j, leftChanges Q i ⟂ₘ rightChanges Q j := by
  rintro ⟨x, x', y₀⟩ ⟨x₀, y, y'⟩
  rw [(rectangle_changes Q h x x' y₀ y).1, (rectangle_changes Q h x₀ x y y').2.1]
  exact (rectangle_changes Q h x x' y y').2.2

/-- The two effects can be read separately without a marked host base.
This holds for arbitrary coordinate index types and arbitrary measurable Ω. -/
theorem rectangle_unmarked_band_separation (Q : A → B → Measure Ω)
    [∀ x y, IsFiniteMeasure (Q x y)] (h : EveryRectangleMetric Q) :
    (∀ x y y', finiteBandPart (leftChanges Q) (Q x y) = finiteBandPart (leftChanges Q) (Q x y')) ∧
    (∀ x x' y, finiteBandRest (leftChanges Q) (Q x y) = finiteBandRest (leftChanges Q) (Q x' y)) ∧
    (∀ x x' y, finiteBandPart (rightChanges Q) (Q x y) = finiteBandPart (rightChanges Q) (Q x' y)) ∧
    (∀ x y y', finiteBandRest (rightChanges Q) (Q x y) = finiteBandRest (rightChanges Q) (Q x y')) ∧
    ∀ x x' y y', finiteBandPart (leftChanges Q) (Q x y) ⟂ₘ finiteBandPart (rightChanges Q) (Q x' y') := by
  have hs := leftChanges_singular_rightChanges Q h
  refine ⟨?_, ?_, ?_, ?_, fun x x' y y' => finiteBandParts_singular _ _ hs _ _⟩
  · intro x y y'
    exact finiteBandPart_eq_of_singular_changes _ _ _
      (fun i => (hs i (x, y, y')).symm) (fun i => (hs i (x, y', y)).symm)
  · intro x x' y
    exact finiteBandRest_eq_of_generated_changes _ _ _
      (CountablyGeneratedAC.generator _ (x, x', y)) (CountablyGeneratedAC.generator _ (x', x, y))
  · intro x x' y
    exact finiteBandPart_eq_of_singular_changes _ _ _
      (hs (x, x', y)) (hs (x', x, y))
  · intro x y y'
    exact finiteBandRest_eq_of_generated_changes _ _ _
      (CountablyGeneratedAC.generator _ (x, y, y')) (CountablyGeneratedAC.generator _ (x, y', y))

#print axioms rectangle_unmarked_band_separation
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {Ω A B : Type*} [MeasurableSpace Ω]

/-- The exact complementary base-cut identity, including both component masses.
After the two row changes attain their intrinsic cut masses, no host mass is
left outside the two generated bands on the entire image rectangle. -/
theorem rectangle_unmarked_exact_cut_partition (Q : A → B → Measure Ω)
    [∀ x y, IsFiniteMeasure (Q x y)] (h : EveryRectangleMetric Q) (mL mR : ℝ≥0∞)
    (hMass : ∀ x y, Q x y univ = mL + mR)
    (hL : ∃ i, leftChanges Q i univ = mL) (hR : ∃ j, rightChanges Q j univ = mR) :
    ∀ x y,
      finiteBandPart (leftChanges Q) (Q x y) univ = mL ∧
      finiteBandPart (rightChanges Q) (Q x y) univ = mR ∧
      finiteBandPart (leftChanges Q) (Q x y) + finiteBandPart (rightChanges Q) (Q x y) = Q x y ∧
      finiteBandPart (leftChanges Q) (Q x y) ⟂ₘ finiteBandPart (rightChanges Q) (Q x y) := by
  obtain ⟨hLsame, hLrest, hRsame, hRrest, hSing⟩ := rectangle_unmarked_band_separation Q h
  let L (x : A) (y : B) := finiteBandPart (leftChanges Q) (Q x y)
  let R (x : A) (y : B) := finiteBandPart (rightChanges Q) (Q x y)
  have hLmass (x x' : A) (y y' : B) : L x y univ = L x' y' univ := by
    calc
      _ = L x y' univ := congrArg (fun ρ : Measure Ω => ρ univ) (hLsame x y y')
      _ = _ := by
        have s := congrArg (fun ρ : Measure Ω => ρ univ)
          (finiteBandPart_add_rest (leftChanges Q) (Q x y'))
        have t := congrArg (fun ρ : Measure Ω => ρ univ)
          (finiteBandPart_add_rest (leftChanges Q) (Q x' y'))
        simp only [Measure.add_apply, hMass] at s t
        rw [hLrest x x' y'] at s
        have hfinite : IsFiniteMeasure (finiteBandRest (leftChanges Q) (Q x' y')) :=
          isFiniteMeasure_of_le (Q x' y') (finiteBandRest_le _ _)
        exact (ENNReal.add_left_inj (measure_ne_top (finiteBandRest (leftChanges Q) (Q x' y')) univ)).mp (s.trans t.symm)
  have hRmass (x x' : A) (y y' : B) : R x y univ = R x' y' univ := by
    calc
      _ = R x' y univ := congrArg (fun ρ : Measure Ω => ρ univ) (hRsame x x' y)
      _ = _ := by
        have s := congrArg (fun ρ : Measure Ω => ρ univ)
          (finiteBandPart_add_rest (rightChanges Q) (Q x' y))
        have t := congrArg (fun ρ : Measure Ω => ρ univ)
          (finiteBandPart_add_rest (rightChanges Q) (Q x' y'))
        simp only [Measure.add_apply, hMass] at s t
        rw [hRrest x' y y'] at s
        have hfinite : IsFiniteMeasure (finiteBandRest (rightChanges Q) (Q x' y')) :=
          isFiniteMeasure_of_le (Q x' y') (finiteBandRest_le _ _)
        exact (ENNReal.add_left_inj (measure_ne_top (finiteBandRest (rightChanges Q) (Q x' y')) univ)).mp (s.trans t.symm)
  obtain ⟨⟨l, l', y₀⟩, hl⟩ := hL
  obtain ⟨⟨x₀, r, r'⟩, hr⟩ := hR
  intro x y
  have hlb : mL ≤ L x y univ := calc
    _ = leftChanges Q (l,l',y₀) univ := hl.symm
    _ ≤ L l y₀ univ := (finiteBandPart_greatest (leftChanges Q)
      (CountablyGeneratedAC.generator _ (l,l',y₀)) Measure.sub_le) _
    _ = _ := hLmass l x y₀ y
  have hrb : mR ≤ R x y univ := calc
    _ = rightChanges Q (x₀,r,r') univ := hr.symm
    _ ≤ R x₀ r univ := (finiteBandPart_greatest (rightChanges Q)
      (CountablyGeneratedAC.generator _ (x₀,r,r')) Measure.sub_le) _
    _ = _ := hRmass x₀ x r y
  have hqty : R x y ≤ finiteBandRest (leftChanges Q) (Q x y) :=
    le_of_le_add_singular ((finiteBandPart_le (rightChanges Q) (Q x y)).trans_eq
      ((add_comm (finiteBandRest (leftChanges Q) (Q x y)) (L x y)).trans
        (finiteBandPart_add_rest (leftChanges Q) (Q x y))).symm)
      (hSing x x y y).symm
  have hsum : L x y + R x y ≤ Q x y := by
    rw [← finiteBandPart_add_rest (leftChanges Q) (Q x y)]
    exact add_le_add le_rfl hqty
  have htot : L x y univ + R x y univ ≤ mL + mR := by
    simpa only [Measure.add_apply, hMass] using hsum univ
  have hn : mL + mR ≠ ∞ := (hMass x y) ▸ measure_ne_top (Q x y) univ
  obtain ⟨hln, hrn⟩ := ENNReal.add_ne_top.mp hn
  have hlex : L x y univ = mL := le_antisymm
    ((ENNReal.add_le_add_iff_right hrn).mp ((add_le_add le_rfl hrb).trans htot)) hlb
  have hrex : R x y univ = mR := le_antisymm
    ((ENNReal.add_le_add_iff_left hln).mp ((add_le_add hlb le_rfl).trans htot)) hrb
  have : IsFiniteMeasure (L x y + R x y) := isFiniteMeasure_of_le (Q x y) hsum
  refine ⟨hlex, hrex, Measure.eq_of_le_of_measure_univ_eq hsum ?_, hSing x x y y⟩
  rw [Measure.add_apply, hlex, hrex, hMass]

#print axioms rectangle_unmarked_exact_cut_partition
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {Ω A B : Type*} [MeasurableSpace Ω]

private theorem restrict_meet (μ ν : Measure Ω) {E : Set Ω} (hE : MeasurableSet E) :
    (μ ⊓ ν).restrict E = μ.restrict E ⊓ ν.restrict E := by
  rw [← sInf_pair, Measure.restrict_sInf_eq_sInf_restrict (by simp) hE, image_pair, sInf_pair]

theorem measure_sub_add_meet (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ - ν + μ ⊓ ν = μ := by
  obtain ⟨E, hE⟩ := exists_isHahnDecomposition μ ν
  have h1 : (μ - ν + μ ⊓ ν).restrict E = μ.restrict E := by
    rw [Measure.restrict_add, restrict_meet μ ν hE.measurableSet,
      inf_eq_left.mpr hE.le_on, Measure.restrict_sub_eq_restrict_sub_restrict hE.measurableSet,
      Measure.sub_eq_zero_of_le hE.le_on, zero_add]
  have h2 : (μ - ν + μ ⊓ ν).restrict Eᶜ = μ.restrict Eᶜ := by
    rw [Measure.restrict_add, restrict_meet μ ν hE.measurableSet.compl,
      inf_eq_right.mpr hE.ge_on_compl,
      Measure.restrict_sub_eq_restrict_sub_restrict hE.measurableSet.compl,
      Measure.sub_add_cancel_of_le hE.ge_on_compl]
  calc
    _ = (μ - ν + μ ⊓ ν).restrict E + (μ - ν + μ ⊓ ν).restrict Eᶜ :=
      (Measure.restrict_add_restrict_compl hE.measurableSet).symm
    _ = μ.restrict E + μ.restrict Eᶜ := congrArg₂ (· + ·) h1 h2
    _ = _ := Measure.restrict_add_restrict_compl hE.measurableSet

theorem overlapDistance_eq_sub_mass (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    overlapDistance μ ν = ((μ - ν) univ).toReal := by
  have hμν := congrArg (fun ρ : Measure Ω => ρ univ) (measure_sub_add_meet μ ν)
  simp only [Measure.add_apply] at hμν
  have hfinite : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  unfold overlapDistance
  rw [← hμν, ENNReal.toReal_add (measure_ne_top (μ - ν) _) (measure_ne_top (μ ⊓ ν) _)]
  exact add_sub_cancel_right _ _

/-- The preceding base-cut theorem with the book's intrinsic distance
hypotheses, without asking for measure differences as extra data. -/
theorem rectangle_unmarked_exact_cut_partition_of_distances (Q : A → B → Measure Ω)
    [∀ x y, IsFiniteMeasure (Q x y)] (h : EveryRectangleMetric Q) (mL mR : ℝ≥0∞)
    (hMass : ∀ x y, Q x y univ = mL + mR)
    (hL : ∃ x x' y, overlapDistance (Q x y) (Q x' y) = mL.toReal)
    (hR : ∃ x y y', overlapDistance (Q x y) (Q x y') = mR.toReal) :
    ∀ x y,
      finiteBandPart (leftChanges Q) (Q x y) univ = mL ∧
      finiteBandPart (rightChanges Q) (Q x y) univ = mR ∧
      finiteBandPart (leftChanges Q) (Q x y) + finiteBandPart (rightChanges Q) (Q x y) = Q x y ∧
      finiteBandPart (leftChanges Q) (Q x y) ⟂ₘ finiteBandPart (rightChanges Q) (Q x y) := by
  obtain ⟨l, l', y₀, hl⟩ := hL
  obtain ⟨x₀, r, r', hr⟩ := hR
  have hn : mL + mR ≠ ∞ := (hMass l y₀) ▸ measure_ne_top (Q l y₀) univ
  obtain ⟨hln, hrn⟩ := ENNReal.add_ne_top.mp hn
  apply rectangle_unmarked_exact_cut_partition Q h mL mR hMass
  · refine ⟨(l,l',y₀), (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hln).mp ?_⟩
    exact (overlapDistance_eq_sub_mass _ _).symm.trans hl
  · refine ⟨(x₀,r,r'), (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hrn).mp ?_⟩
    exact (overlapDistance_eq_sub_mass _ _).symm.trans hr

#print axioms rectangle_unmarked_exact_cut_partition_of_distances
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {Ω A B : Type*} [MeasurableSpace Ω]

/-- Complementary cuts can be rebuilt from the unmarked isometric image alone.
The two physical readouts have their prescribed masses and, at every image law,
are the greatest submeasures in the two respective generated bands. -/
theorem unmarked_rectangle_observable_cuts (Q : A → B → Measure Ω)
    [∀ x y, IsFiniteMeasure (Q x y)] (h : EveryRectangleMetric Q) (mL mR : ℝ≥0∞)
    (hMass : ∀ x y, Q x y univ = mL + mR)
    (hL : ∃ x x' y, overlapDistance (Q x y) (Q x' y) = mL.toReal)
    (hR : ∃ x y y', overlapDistance (Q x y) (Q x y') = mR.toReal) :
    ∃ L : A → Measure Ω, ∃ R : B → Measure Ω,
      (∀ x, L x univ = mL) ∧ (∀ y, R y univ = mR) ∧
      (∀ x y, L x + R y = Q x y) ∧ (∀ x y, L x ⟂ₘ R y) ∧
      (∀ x y, IsGreatest {μ | μ ≤ Q x y ∧ CountablyGeneratedAC (leftChanges Q) μ} (L x)) ∧
      (∀ x y, IsGreatest {μ | μ ≤ Q x y ∧ CountablyGeneratedAC (rightChanges Q) μ} (R y)) := by
  have hcut := rectangle_unmarked_exact_cut_partition_of_distances Q h mL mR hMass hL hR
  obtain ⟨x₀, _, y₀, _⟩ := hL
  obtain ⟨hLsame, _, hRsame, _, _⟩ := rectangle_unmarked_band_separation Q h
  let L (x : A) := finiteBandPart (leftChanges Q) (Q x y₀)
  let R (y : B) := finiteBandPart (rightChanges Q) (Q x₀ y)
  have hLrep (x : A) (y : B) : L x = finiteBandPart (leftChanges Q) (Q x y) := hLsame x y₀ y
  have hRrep (x : A) (y : B) : R y = finiteBandPart (rightChanges Q) (Q x y) := hRsame x₀ x y
  refine ⟨L, R, fun x => (hcut x y₀).1, fun y => (hcut x₀ y).2.1, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [hLrep x y, hRrep x y]
    exact (hcut x y).2.2.1
  · intro x y
    rw [hLrep x y, hRrep x y]
    exact (hcut x y).2.2.2
  · intro x y
    rw [hLrep x y]
    exact ⟨⟨finiteBandPart_le _ _, finiteBandPart_mem _ _⟩,
      fun _ hμ => finiteBandPart_greatest _ hμ.2 hμ.1⟩
  · intro x y
    rw [hRrep x y]
    exact ⟨⟨finiteBandPart_le _ _, finiteBandPart_mem _ _⟩,
      fun _ hμ => finiteBandPart_greatest _ hμ.2 hμ.1⟩

#print axioms unmarked_rectangle_observable_cuts
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {Ω I J : Type*} [MeasurableSpace Ω]

/-- Countable control is stable under replacing each generator by
countably many generators of a second family. -/
theorem CountablyGeneratedAC.of_generators {G : I → Measure Ω} {H : J → Measure Ω}
    {μ : Measure Ω} (hm : CountablyGeneratedAC G μ)
    (h : ∀ i, CountablyGeneratedAC H (G i)) : CountablyGeneratedAC H μ := by
  obtain ⟨K, hK, hμ⟩ := hm
  have : Countable K := hK.to_subtype
  choose L hL hG using fun i : K => h i
  let D := ⋃ i : K, L i
  have hD : D.Countable := countable_iUnion hL
  refine ⟨D, hD, hμ.trans (Measure.absolutelyContinuous_sum_left (fun i => ?_))⟩
  apply (hG i).trans
  apply Measure.absolutelyContinuous_sum_left
  intro j
  exact (Measure.le_sum (fun k : D => H k) ⟨j, mem_iUnion.mpr ⟨i, j.2⟩⟩).absolutelyContinuous

theorem finiteBandPart_mono_family (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]
    (H : J → Measure Ω) [∀ j, IsFiniteMeasure (H j)]
    (h : ∀ i, CountablyGeneratedAC H (G i)) (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart G μ ≤ finiteBandPart H μ :=
  finiteBandPart_greatest _ ((finiteBandPart_mem _ _).of_generators h) (finiteBandPart_le _ _)

theorem finiteBandPart_eq_family (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]
    (H : J → Measure Ω) [∀ j, IsFiniteMeasure (H j)]
    (h : ∀ i, CountablyGeneratedAC H (G i)) (h' : ∀ j, CountablyGeneratedAC G (H j))
    (μ : Measure Ω) [IsFiniteMeasure μ] : finiteBandPart G μ = finiteBandPart H μ :=
  le_antisymm (finiteBandPart_mono_family _ _ h _) (finiteBandPart_mono_family _ _ h' _)

private theorem below_left_of_singular_right {a b c : Measure Ω}
    (hle : a ≤ b + c) (hs : a ⟂ₘ c) : a ≤ b := by
  obtain ⟨E, hE, hA, hC⟩ := hs
  have ha : a.restrict Eᶜ = a := by
    have e := Measure.restrict_add_restrict_compl (μ := a) hE
    rwa [Measure.restrict_zero_set hA, zero_add] at e
  calc
    a = a.restrict Eᶜ := ha.symm
    _ ≤ (b + c).restrict Eᶜ := Measure.restrict_mono_measure hle _
    _ = b.restrict Eᶜ := by rw [Measure.restrict_add, Measure.restrict_zero_set hC, add_zero]
    _ ≤ b := Measure.restrict_le_self

theorem finiteBandPart_eq_add_of_disjoint_span {K : Type*}
    (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]
    (H : J → Measure Ω) [∀ j, IsFiniteMeasure (H j)]
    (U : K → Measure Ω) [∀ k, IsFiniteMeasure (U k)]
    (hG : ∀ i, CountablyGeneratedAC U (G i)) (hH : ∀ j, CountablyGeneratedAC U (H j))
    (hU : ∀ k, CountablyGeneratedAC (Sum.elim G H) (U k))
    (hs : ∀ i j, G i ⟂ₘ H j) (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart U μ = finiteBandPart G μ + finiteBandPart H μ := by
  let g := finiteBandPart G μ
  let h := finiteBandPart H μ
  have hsing : g ⟂ₘ h := finiteBandParts_singular _ _ hs _ _
  have hh : h ≤ finiteBandRest G μ := below_left_of_singular_right
    ((finiteBandPart_le H μ).trans_eq
      ((add_comm (finiteBandRest G μ) g).trans (finiteBandPart_add_rest G μ)).symm) hsing.symm
  have hle : g + h ≤ μ := by
    rw [← finiteBandPart_add_rest G μ]
    exact add_le_add le_rfl hh
  have : IsFiniteMeasure (g + h) := isFiniteMeasure_of_le μ hle
  let r := μ - (g + h)
  have hr : g + h + r = μ := by
    rw [add_comm (g + h) r]
    exact Measure.sub_add_cancel_of_le hle
  have hrg : r ≤ finiteBandRest G μ := by
    apply Measure.sub_le_of_le_add
    calc
      μ = g + finiteBandRest G μ := (finiteBandPart_add_rest G μ).symm
      _ ≤ g + finiteBandRest G μ + h := Measure.le_add_right le_rfl
      _ = _ := by ac_rfl
  have hrh : r ≤ finiteBandRest H μ := by
    apply Measure.sub_le_of_le_add
    calc
      μ = h + finiteBandRest H μ := (finiteBandPart_add_rest H μ).symm
      _ ≤ h + finiteBandRest H μ + g := Measure.le_add_right le_rfl
      _ = _ := by ac_rfl
  refine finiteBandPart_eq_of_split U hr
    (((finiteBandPart_mem G μ).of_generators hG).add ((finiteBandPart_mem H μ).of_generators hH)) ?_
  intro k
  apply ((hU k).singular_of_each ?_).symm
  intro i
  cases i with
  | inl i => exact ((finiteBandRest_singular G μ i).mono hrg le_rfl).symm
  | inr j => exact ((finiteBandRest_singular H μ j).mono hrh le_rfl).symm

/-- Enough to compare two generated projections on a set of measures
whose own band contains the second generating family. -/
theorem finiteBandPart_global_eq_of_agree_on_generators {K : Type*}
    (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]
    (H : J → Measure Ω) [∀ j, IsFiniteMeasure (H j)]
    (P : K → Measure Ω) [∀ k, IsFiniteMeasure (P k)]
    (hG : ∀ i, CountablyGeneratedAC H (G i)) (hH : ∀ j, CountablyGeneratedAC P (H j))
    (hEq : ∀ k, finiteBandPart G (P k) = finiteBandPart H (P k))
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart G μ = finiteBandPart H μ := by
  apply finiteBandPart_eq_family G H hG _ μ
  intro j
  have s : IsFiniteMeasure (finiteBandRest G (H j)) :=
    isFiniteMeasure_of_le _ (finiteBandRest_le _ _)
  have hs (k : K) : finiteBandRest G (H j) ⟂ₘ P k := by
    rw [← finiteBandPart_add_rest H (P k), ← hEq k]
    exact ((finiteBandPart_mem G (P k)).singular_of_each
      (fun i => (finiteBandRest_singular G (H j) i).symm)).symm.add_right
      ((finiteBandRest_singular H (P k) j).mono le_rfl (finiteBandRest_le G (H j))).symm
  have hzero := (Measure.MutuallySingular.self_iff _).mp
    (((hH j).mono (finiteBandRest_le G (H j))).singular_of_each fun k => (hs k).symm)
  have heq := finiteBandPart_add_rest G (H j)
  rw [hzero, add_zero] at heq
  exact heq ▸ finiteBandPart_mem G (H j)

#print axioms finiteBandPart_eq_add_of_disjoint_span
#print axioms finiteBandPart_global_eq_of_agree_on_generators
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

structure CutPairs (P : Y → Measure X) (E : Set X) where
  l : Y
  r : Y
  same : (P l).restrict Eᶜ = (P r).restrict Eᶜ

noncomputable def cutChanges (P : Y → Measure X) (T : Y → Measure Ω)
    (E : Set X) (q : CutPairs P E) : Measure Ω :=
  T q.l - T q.r

theorem CutPairs.off_subset {P : Y → Measure X} {A B : Set X} (hAB : A ⊆ B)
    (q : CutPairs P A) : (P q.l).restrict Bᶜ = (P q.r).restrict Bᶜ := by
  have hs : Bᶜ ⊆ Aᶜ := compl_subset_compl.mpr hAB
  rw [← Measure.restrict_restrict_of_subset (μ := P q.l) hs,
    ← Measure.restrict_restrict_of_subset (μ := P q.r) hs, q.same]

theorem cutChanges_generator_of_subset (P : Y → Measure X) (T : Y → Measure Ω)
    {A B : Set X} (hAB : A ⊆ B) (q : CutPairs P A) :
    CountablyGeneratedAC (cutChanges P T B) (cutChanges P T A q) := by
  let r : CutPairs P B := ⟨q.l, q.r, CutPairs.off_subset hAB q⟩
  let G : CutPairs P B → Measure Ω := cutChanges P T B
  have hg : CountablyGeneratedAC G (G r) := CountablyGeneratedAC.generator G r
  change CountablyGeneratedAC G (G r)
  exact hg
/-- Only the pullback base is used for pasting and cuts. -/
structure BaseSigma (X : Type*) [m : MeasurableSpace X] where
  sigma : MeasurableSpace X
  below : sigma ≤ m

/-- The family can paste across exactly the admitted base events. -/
def PastingsClosed (b : BaseSigma X) (P : Y → Measure X) : Prop :=
  ∀ (E : Set X), MeasurableSet[b.sigma] E → ∀ a a' : Y,
    ∃ w : Y, P w = (P a).restrict E + (P a').restrict Eᶜ

instance (P : Y → Measure X) (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)]
    (E : Set X) (q : CutPairs P E) : IsFiniteMeasure (cutChanges P T E q) := by
  unfold cutChanges
  infer_instance

/-- The two successive changes are actual members of the original
family. No rank, common image domination, or spatial mark is needed. -/
theorem exists_cut_union_pasting {b : BaseSigma X} {P : Y → Measure X}
    (hF : PastingsClosed b P) {A B : Set X} (hA : MeasurableSet[b.sigma] A)
    (hB : MeasurableSet[b.sigma] B) (q : CutPairs P (A ∪ B)) :
    ∃ w : Y, (P q.l).restrict Aᶜ = (P w).restrict Aᶜ ∧
      (P w).restrict Bᶜ = (P q.r).restrict Bᶜ := by
  obtain ⟨w, hw⟩ := hF A hA q.r q.l
  have ha : MeasurableSet A := b.below _ hA
  have hb : MeasurableSet B := b.below _ hB
  refine ⟨w, ?_, ?_⟩
  · rw [hw]
    have e : ((P q.r).restrict A).restrict Aᶜ = 0 := calc
      _ = (P q.r).restrict (Aᶜ ∩ A) := Measure.restrict_restrict ha.compl
      _ = 0 := by rw [compl_inter_self, Measure.restrict_empty]
    have r : ((P q.l).restrict Aᶜ).restrict Aᶜ = (P q.l).restrict Aᶜ :=
      Measure.restrict_restrict_of_subset subset_rfl
    rw [Measure.restrict_add, e, r, zero_add]
  · rw [hw]
    have he : Bᶜ ∩ Aᶜ = (A ∪ B)ᶜ := by rw [compl_union, inter_comm]
    have e : ((P q.l).restrict Aᶜ).restrict Bᶜ = ((P q.r).restrict Aᶜ).restrict Bᶜ := calc
      _ = (P q.l).restrict (Bᶜ ∩ Aᶜ) := Measure.restrict_restrict hb.compl
      _ = (P q.l).restrict (A ∪ B)ᶜ := congrArg (Measure.restrict (P q.l)) he
      _ = (P q.r).restrict (A ∪ B)ᶜ := q.same
      _ = (P q.r).restrict (Bᶜ ∩ Aᶜ) := congrArg (Measure.restrict (P q.r)) he.symm
      _ = _ := (Measure.restrict_restrict hb.compl).symm
    calc
      _ = ((P q.r).restrict A).restrict Bᶜ + ((P q.l).restrict Aᶜ).restrict Bᶜ :=
        Measure.restrict_add ((P q.r).restrict A) ((P q.l).restrict Aᶜ) Bᶜ
      _ = ((P q.r).restrict A).restrict Bᶜ + ((P q.r).restrict Aᶜ).restrict Bᶜ := congrArg (_ + ·) e
      _ = ((P q.r).restrict A + (P q.r).restrict Aᶜ).restrict Bᶜ := (Measure.restrict_add ((P q.r).restrict A) ((P q.r).restrict Aᶜ) Bᶜ).symm
      _ = _ := congrArg (fun m : Measure X => m.restrict Bᶜ) (Measure.restrict_add_restrict_compl ha)

private theorem subtract_triangle (a b c : Measure Ω)
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] :
    a - c ≤ (a - b) + (b - c) := by
  have hab := (Measure.sub_le_iff_le_add (μ := a) (ν := b) (ξ := a - b)).mp le_rfl
  have hbc := (Measure.sub_le_iff_le_add (μ := b) (ν := c) (ξ := b - c)).mp le_rfl
  apply Measure.sub_le_of_le_add
  calc
    a ≤ _ := hab
    _ ≤ (a - b) + ((b - c) + c) := add_le_add le_rfl hbc
    _ = _ := by ac_rfl

/-- Every difference across a union is in the band jointly generated by
the two side families, including non-disjoint cuts. -/
theorem cutChanges_union_in_sum {b : BaseSigma X} (P : Y → Measure X)
    (hF : PastingsClosed b P) (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)]
    {A B : Set X} (hA : MeasurableSet[b.sigma] A) (hB : MeasurableSet[b.sigma] B)
    (q : CutPairs P (A ∪ B)) :
    CountablyGeneratedAC (Sum.elim (cutChanges P T A) (cutChanges P T B))
      (cutChanges P T (A ∪ B) q) := by
  obtain ⟨w, h1, h2⟩ := exists_cut_union_pasting hF hA hB q
  let G := Sum.elim (cutChanges P T A) (cutChanges P T B)
  have g1 : CountablyGeneratedAC G (T q.l - T w) :=
    CountablyGeneratedAC.generator G (Sum.inl ⟨q.l,w,h1⟩)
  have g2 : CountablyGeneratedAC G (T w - T q.r) :=
    CountablyGeneratedAC.generator G (Sum.inr ⟨w,q.r,h2⟩)
  exact (g1.add g2).mono (subtract_triangle _ _ _)

def ComplementaryCutSingular (b : BaseSigma X) (P : Y → Measure X) (T : Y → Measure Ω) : Prop :=
  ∀ A : Set X, MeasurableSet[b.sigma] A → ∀ (i : CutPairs P A) (j : CutPairs P Aᶜ),
    cutChanges P T A i ⟂ₘ cutChanges P T Aᶜ j

theorem cutChanges_disjoint {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω}
    (h : ComplementaryCutSingular b P T) {A B : Set X} (hA : MeasurableSet[b.sigma] A)
    (hAB : Disjoint A B) (i : CutPairs P A) (j : CutPairs P B) :
    cutChanges P T A i ⟂ₘ cutChanges P T B j := by
  have hBA : B ⊆ Aᶜ := fun _ hx hxa => Set.disjoint_left.mp hAB hxa hx
  exact h A hA i ⟨j.l, j.r, CutPairs.off_subset hBA j⟩

/-- Exact global additive identity for the two positive cut projectors,
on every finite host test law, not just the reconstructed images. -/
theorem recoveredCut_disjoint_add {b : BaseSigma X} (P : Y → Measure X)
    (hF : PastingsClosed b P) (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)]
    (hs : ComplementaryCutSingular b P T) {A B : Set X} (hA : MeasurableSet[b.sigma] A)
    (hB : MeasurableSet[b.sigma] B) (hd : Disjoint A B) (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (cutChanges P T (A ∪ B)) μ =
      finiteBandPart (cutChanges P T A) μ + finiteBandPart (cutChanges P T B) μ :=
  finiteBandPart_eq_add_of_disjoint_span _ _ _
    (cutChanges_generator_of_subset P T subset_union_left)
    (cutChanges_generator_of_subset P T subset_union_right)
    (cutChanges_union_in_sum P hF T hA hB) (cutChanges_disjoint hs hA hd) μ

#print axioms recoveredCut_disjoint_add
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Y → Measure X}

noncomputable def countableCutChanges (P : Y → Measure X) (T : Y → Measure Ω) (E : ℕ → Set X)
    (j : Σ n : ℕ, CutPairs P (E n)) : Measure Ω := cutChanges P T (E j.1) j.2

instance (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)] (E : ℕ → Set X)
    (j : Σ n : ℕ, CutPairs P (E n)) : IsFiniteMeasure (countableCutChanges P T E j) := by
  unfold countableCutChanges
  infer_instance

/-- The mass already proved at each cut on the image family. Formulating
it via any original lift is exactly the common base marginal condition. -/
def CutMassReadout (b : BaseSigma X) (P : Y → Measure X) (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)] : Prop :=
  ∀ (E : Set X), MeasurableSet[b.sigma] E → ∀ ρ : Y,
    (finiteBandPart (cutChanges P T E) (T ρ)) univ = (P ρ) E

private def cutPrefix (E : ℕ → Set X) : ℕ → Set X
  | 0 => E 0
  | n + 1 => cutPrefix E n ∪ E (n + 1)

omit [MeasurableSpace X] in
private theorem cutPrefix_eq_accumulate (E : ℕ → Set X) (n : ℕ) :
    cutPrefix E n = Set.accumulate E n := by
  induction n with
  | zero => exact (Set.accumulate_zero_nat E).symm
  | succ n hn =>
    change cutPrefix E n ∪ E (n + 1) = Set.accumulate E (n + 1)
    rw [hn, Set.accumulate_succ]

private theorem measurable_base_accumulate (b : BaseSigma X) {E : ℕ → Set X}
    (hE : ∀ n, MeasurableSet[b.sigma] (E n)) (n : ℕ) :
    MeasurableSet[b.sigma] (cutPrefix E n) := by
  induction n with
  | zero => exact hE 0
  | succ n hn => exact hn.union (hE (n + 1))

private theorem finite_cut_gen_in_countable {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)] (E : ℕ → Set X)
    (hE : ∀ n, MeasurableSet[b.sigma] (E n)) (n : ℕ) (i : CutPairs P (cutPrefix E n)) :
    CountablyGeneratedAC (countableCutChanges P T E) (cutChanges P T (cutPrefix E n) i) := by
  induction n with
  | zero =>
    exact CountablyGeneratedAC.generator (countableCutChanges P T E) ⟨0, i⟩
  | succ n hn =>
    refine (cutChanges_union_in_sum P hF T (measurable_base_accumulate b hE n) (hE _) i).of_generators ?_
    intro j
    cases j with
    | inl j => exact hn j
    | inr j => exact CountablyGeneratedAC.generator (countableCutChanges P T E) ⟨n + 1, j⟩

/-- Countable base unions recover the band generated jointly by the
individual cuts. Valid globally on each finite host test law, even
without common domination of the image family. -/
theorem recoveredCut_countable_join {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)] (hm : CutMassReadout b P T)
    (E : ℕ → Set X) (hE : ∀ n, MeasurableSet[b.sigma] (E n))
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (cutChanges P T (⋃ n, E n)) μ =
      finiteBandPart (countableCutChanges P T E) μ := by
  let U := ⋃ n, E n
  let G := countableCutChanges P T E
  let H := cutChanges P T U
  have hGU (j : Σ n : ℕ, CutPairs P (E n)) : CountablyGeneratedAC H (G j) :=
    cutChanges_generator_of_subset P T (subset_iUnion E j.1) j.2
  have hHU (j : CutPairs P U) : CountablyGeneratedAC T (H j) :=
    (CountablyGeneratedAC.generator T j.l).mono Measure.sub_le
  symm
  refine finiteBandPart_global_eq_of_agree_on_generators G H T hGU hHU ?_ μ
  intro p
  have hle := finiteBandPart_mono_family G H hGU (T p)
  have : IsFiniteMeasure (finiteBandPart G (T p)) :=
    isFiniteMeasure_of_le _ (finiteBandPart_le _ _)
  apply Measure.eq_of_le_of_measure_univ_eq hle
  apply le_antisymm (hle univ)
  rw [show finiteBandPart H (T p) univ = (P p) U from hm U (MeasurableSet.iUnion hE) p]
  have hU : U = ⋃ n, cutPrefix E n := by
    simp_rw [cutPrefix_eq_accumulate]
    exact Set.iUnion_accumulate.symm
  have hmono : Monotone (cutPrefix E) := by
    intro i j hij
    rw [cutPrefix_eq_accumulate, cutPrefix_eq_accumulate]
    exact Set.monotone_accumulate hij
  rw [hU, hmono.measure_iUnion]
  exact iSup_le (fun n => by
    rw [← hm (cutPrefix E n) (measurable_base_accumulate b hE n) p]
    exact (finiteBandPart_mono_family _ G (finite_cut_gen_in_countable hF T E hE n) (T p)) univ)

#print axioms recoveredCut_countable_join
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {Ω X Y I J : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Y → Measure X}

theorem sum_cutChanges_finite (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ a, IsFiniteMeasure (T a)] (A B : Set X) :
    ∀ i, IsFiniteMeasure (Sum.elim (cutChanges P T A) (cutChanges P T B) i) := by
  intro i
  cases i with
  | inl i => exact inferInstanceAs (IsFiniteMeasure (cutChanges P T A i))
  | inr i => exact inferInstanceAs (IsFiniteMeasure (cutChanges P T B i))

/-- Finite join without a disjointness assumption: exactly the band
generated by the sum-type family, not the sum of projected values. -/
theorem recoveredCut_union {b : BaseSigma X}
    (hF : PastingsClosed b P) (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)]
    {A B : Set X} (hA : MeasurableSet[b.sigma] A) (hB : MeasurableSet[b.sigma] B)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    letI := sum_cutChanges_finite P T A B
    finiteBandPart (cutChanges P T (A ∪ B)) μ =
      finiteBandPart (Sum.elim (cutChanges P T A) (cutChanges P T B)) μ := by
  have := sum_cutChanges_finite P T A B
  refine finiteBandPart_eq_family _ _ (cutChanges_union_in_sum P hF T hA hB) ?_ μ
  intro j
  cases j with
  | inl j => exact cutChanges_generator_of_subset P T subset_union_left j
  | inr j => exact cutChanges_generator_of_subset P T subset_union_right j

theorem finiteBandPart_comp_of_subset
    (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]
    (H : J → Measure Ω) [∀ j, IsFiniteMeasure (H j)]
    (hGH : ∀ i, CountablyGeneratedAC H (G i)) (μ : Measure Ω) [IsFiniteMeasure μ] :
    letI : IsFiniteMeasure (finiteBandPart H μ) := isFiniteMeasure_of_le μ (finiteBandPart_le H μ)
    finiteBandPart G (finiteBandPart H μ) = finiteBandPart G μ := by
  have : IsFiniteMeasure (finiteBandPart H μ) := isFiniteMeasure_of_le μ (finiteBandPart_le H μ)
  apply le_antisymm
  · exact finiteBandPart_greatest G (finiteBandPart_mem G _)
      ((finiteBandPart_le G _).trans (finiteBandPart_le H μ))
  · exact finiteBandPart_greatest G (finiteBandPart_mem G μ)
      (finiteBandPart_mono_family G H hGH μ)

theorem recoveredCut_intersection {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)]
    (hs : ComplementaryCutSingular b P T) {A B : Set X}
    (hA : MeasurableSet[b.sigma] A) (hB : MeasurableSet[b.sigma] B)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    letI : IsFiniteMeasure (finiteBandPart (cutChanges P T B) μ) :=
      isFiniteMeasure_of_le μ (finiteBandPart_le _ _)
    finiteBandPart (cutChanges P T A) (finiteBandPart (cutChanges P T B) μ) =
      finiteBandPart (cutChanges P T (A ∩ B)) μ := by
  let ν := finiteBandPart (cutChanges P T B) μ
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ (finiteBandPart_le _ _)
  have hd : Disjoint (A ∩ B) (A \ B) := Set.disjoint_left.mpr fun x hx hy => hy.2 hx.2
  have hBdiff : Disjoint (A \ B) B := Set.disjoint_left.mpr fun x hx hy => hx.2 hy
  have hu : (A ∩ B) ∪ (A \ B) = A := by
    ext x
    simp only [Set.mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  have h0 : finiteBandPart (cutChanges P T (A \ B)) ν = 0 :=
    finiteBandPart_eq_zero_of_singular _ _ (fun i =>
      (finiteBandPart_mem (cutChanges P T B) μ).singular_of_each
        (fun j => (cutChanges_disjoint hs (hA.diff hB) hBdiff i j).symm))
  calc
    _ = finiteBandPart (cutChanges P T ((A ∩ B) ∪ (A \ B))) ν :=
      (congrArg (fun E => finiteBandPart (cutChanges P T E) ν) hu).symm
    _ = finiteBandPart (cutChanges P T (A ∩ B)) ν + finiteBandPart (cutChanges P T (A \ B)) ν :=
      recoveredCut_disjoint_add P hF T hs (hA.inter hB) (hA.diff hB) hd ν
    _ = finiteBandPart (cutChanges P T (A ∩ B)) μ := by
      simpa only [h0, add_zero] using finiteBandPart_comp_of_subset (cutChanges P T (A ∩ B))
        (cutChanges P T B) (cutChanges_generator_of_subset P T inter_subset_right) μ

theorem recoveredCut_complement {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)]
    (hs : ComplementaryCutSingular b P T) {A : Set X} (hA : MeasurableSet[b.sigma] A)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (cutChanges P T Set.univ) μ =
      finiteBandPart (cutChanges P T A) μ + finiteBandPart (cutChanges P T Aᶜ) μ := by
  exact (congrArg (fun E => finiteBandPart (cutChanges P T E) μ) (Set.union_compl_self A)).symm.trans
    (recoveredCut_disjoint_add P hF T hs hA hA.compl disjoint_compl_right μ)

#print axioms recoveredCut_union
#print axioms recoveredCut_intersection
#print axioms recoveredCut_complement
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Y → Measure X}

noncomputable def cutPasting {b : BaseSigma X} (hF : PastingsClosed b P)
    {A : Set X} (hA : MeasurableSet[b.sigma] A) (ρ η : Y) : Y :=
  Classical.choose (hF A hA ρ η)

private theorem cutPasting_eq {b : BaseSigma X} (hF : PastingsClosed b P)
    {A : Set X} (hA : MeasurableSet[b.sigma] A) (ρ η : Y) :
    P (cutPasting hF hA ρ η) = (P ρ).restrict A + (P η).restrict Aᶜ :=
  Classical.choose_spec (hF A hA ρ η)

private theorem cutPasting_left {b : BaseSigma X} (hF : PastingsClosed b P)
    {A : Set X} (hA : MeasurableSet[b.sigma] A) (ρ η : Y) :
    (P (cutPasting hF hA ρ η)).restrict A = (P ρ).restrict A := by
  have h : MeasurableSet A := b.below _ hA
  rw [cutPasting_eq hF hA ρ η, Measure.restrict_add, Measure.restrict_restrict_of_subset (μ := P ρ) subset_rfl,
    Measure.restrict_restrict h, inter_compl_self, Measure.restrict_empty, add_zero]

private theorem cutPasting_right {b : BaseSigma X} (hF : PastingsClosed b P)
    {A : Set X} (hA : MeasurableSet[b.sigma] A) (ρ η : Y) :
    (P (cutPasting hF hA ρ η)).restrict Aᶜ = (P η).restrict Aᶜ := by
  have h : MeasurableSet A := b.below _ hA
  rw [cutPasting_eq hF hA ρ η, Measure.restrict_add, Measure.restrict_restrict_of_subset (μ := P η) subset_rfl,
    Measure.restrict_restrict h.compl, compl_inter_self, Measure.restrict_empty, zero_add]

private theorem overlapDistance_pasting {b : BaseSigma X} (hF : PastingsClosed b P)
    [∀ p : Y, IsFiniteMeasure (P p)] {A : Set X} (hA : MeasurableSet[b.sigma] A)
    (ρ η ρ' η' : Y) :
    overlapDistance (P (cutPasting hF hA ρ η)) (P (cutPasting hF hA ρ' η')) =
      overlapDistance ((P ρ).restrict A) ((P ρ').restrict A) +
        overlapDistance ((P η).restrict Aᶜ) ((P η').restrict Aᶜ) := by
  let u := P (cutPasting hF hA ρ η)
  let v := P (cutPasting hF hA ρ' η')
  have : IsFiniteMeasure u := inferInstanceAs (IsFiniteMeasure (P (cutPasting hF hA ρ η)))
  have : IsFiniteMeasure v := inferInstanceAs (IsFiniteMeasure (P (cutPasting hF hA ρ' η')))
  have h : MeasurableSet A := b.below _ hA
  have hg : u - v = ((P ρ).restrict A - (P ρ').restrict A) +
      ((P η).restrict Aᶜ - (P η').restrict Aᶜ) := by
    calc
      _ = (u-v).restrict A + (u-v).restrict Aᶜ := (Measure.restrict_add_restrict_compl h).symm
      _ = _ := by
        simp only [Measure.restrict_sub_eq_restrict_sub_restrict h,
          Measure.restrict_sub_eq_restrict_sub_restrict h.compl, u, v, cutPasting_left, cutPasting_right]
  rw [overlapDistance_eq_sub_mass, overlapDistance_eq_sub_mass, overlapDistance_eq_sub_mass]
  change ((u-v) univ).toReal = _
  rw [hg, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

private theorem overlapDistance_self (a : Measure Ω) : overlapDistance a a = 0 := by
  simp [overlapDistance]

private theorem images_eq_of_law_eq (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ a, IsFiniteMeasure (T a)] [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ ρ η : Y, overlapDistance (T ρ) (T η) = overlapDistance (P ρ) (P η))
    {x z : Y} (he : P x = P z) : T x = T z := by
  have hh := hT x z
  rw [he, overlapDistance_self, overlapDistance_eq_sub_mass] at hh
  have hh' := hT z x
  rw [he, overlapDistance_self, overlapDistance_eq_sub_mass] at hh'
  have h1 : (T x - T z) univ = 0 :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp (by simpa using hh)
  have h2 : (T z - T x) univ = 0 :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp (by simpa using hh')
  apply le_antisymm
  · have hsub := Measure.measure_univ_eq_zero.mp h1
    simpa using (Measure.sub_le_iff_le_add (ξ := 0)).mp hsub.le
  · have hsub := Measure.measure_univ_eq_zero.mp h2
    simpa using (Measure.sub_le_iff_le_add (ξ := 0)).mp hsub.le

/-- The verified complementary rectangle argument gives singularity for
the actual generators of distinct complementary recovered cuts. -/
theorem complementaryCutSingular_of_isometry {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)] [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ ρ η : Y, overlapDistance (T ρ) (T η) = overlapDistance (P ρ) (P η)) :
    ComplementaryCutSingular b P T := by
  intro A hA i j
  let Q (ρ η : Y) := T (cutPasting hF hA ρ η)
  have : ∀ (ρ η : Y), IsFiniteMeasure (Q ρ η) := fun _ _ => inferInstance
  have hrect : EveryRectangleMetric Q := by
    intro x x' y y'
    simp [Q, hT, overlapDistance_pasting hF hA, overlapDistance_self]
    exact ⟨add_comm _ _, add_comm _ _⟩
  let ρ := i.l
  let η := i.r
  let σ := j.l
  let τ := j.r
  have h : MeasurableSet A := b.below _ hA
  have hp (x y z : Y) (he : P (cutPasting hF hA x y) = P z) : Q x y = T z :=
    images_eq_of_law_eq P T hT he
  have hSelf (a : Y) : Q a a = T a := hp a a a
    ((cutPasting_eq hF hA a a).trans (Measure.restrict_add_restrict_compl h))
  have hLeft : Q η ρ = T η := by
    apply hp
    have he : (P ρ).restrict Aᶜ = (P η).restrict Aᶜ := i.same
    rw [cutPasting_eq hF hA η ρ, he, Measure.restrict_add_restrict_compl h]
  have hRight : Q σ τ = T τ := by
    apply hp
    have he : (P σ).restrict A = (P τ).restrict A := by simpa only [compl_compl] using j.same
    rw [cutPasting_eq hF hA σ τ, he, Measure.restrict_add_restrict_compl h]
  have hs := leftChanges_singular_rightChanges Q hrect (ρ,η,ρ) (σ,σ,τ)
  change (Q ρ ρ - Q η ρ) ⟂ₘ (Q σ σ - Q σ τ) at hs
  rw [hSelf ρ, hSelf σ, hLeft, hRight] at hs
  exact hs

#print axioms complementaryCutSingular_of_isometry
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {Ω I : Type*} [MeasurableSpace Ω]

theorem finiteBandPart_smul_nnreal (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (c : NNReal) :
    finiteBandPart G (c • μ) = c • finiteBandPart G μ := by
  refine finiteBandPart_eq_of_split G (b := c • finiteBandRest G μ) ?_
    ((finiteBandPart_mem G μ).smul (c : ℝ≥0∞))
    (fun i => (finiteBandRest_singular G μ i).smul_nnreal c)
  rw [← smul_add, finiteBandPart_add_rest]

theorem finiteBandPart_idempotent (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    letI : IsFiniteMeasure (finiteBandPart G μ) := isFiniteMeasure_of_le μ (finiteBandPart_le G μ)
    finiteBandPart G (finiteBandPart G μ) = finiteBandPart G μ :=
  finiteBandPart_comp_of_subset G G (CountablyGeneratedAC.generator G) μ

#print axioms finiteBandPart_smul_nnreal
#print axioms finiteBandPart_idempotent
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Y → Measure X}

/-- The fixed base marginal, expressed directly on pulled-back base cuts. -/
def CommonBaseMarginal (b : BaseSigma X) (P : Y → Measure X) : Prop :=
  ∀ E : Set X, MeasurableSet[b.sigma] E → ∀ a a' : Y, (P a) E = (P a') E

/-- Book's precise input from rank at the base-cut stage: each cut has two
singular restrictions of available rows. A null cut permits the same row. -/
def SingularRowsOnCuts (b : BaseSigma X) (P : Y → Measure X) : Prop :=
  ∀ E : Set X, MeasurableSet[b.sigma] E → ∃ a a' : Y,
    (P a).restrict E ⟂ₘ (P a').restrict E

private theorem recoveredCut_same_left_family {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)] [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ ρ η : Y, overlapDistance (T ρ) (T η) = overlapDistance (P ρ) (P η))
    {A : Set X} (hA : MeasurableSet[b.sigma] A) (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (cutChanges P T A) μ =
      finiteBandPart (leftChanges (fun ρ η => T (cutPasting hF hA ρ η))) μ := by
  let Q (ρ η : Y) := T (cutPasting hF hA ρ η)
  have h : MeasurableSet A := b.below _ hA
  have hSelf (a : Y) : Q a a = T a := images_eq_of_law_eq P T hT
    ((cutPasting_eq hF hA a a).trans (Measure.restrict_add_restrict_compl h))
  refine finiteBandPart_eq_family (cutChanges P T A) (leftChanges Q) ?_ ?_ μ
  · intro i
    have hAlt : Q i.r i.l = T i.r := by
      apply images_eq_of_law_eq P T hT
      rw [cutPasting_eq hF hA i.r i.l, i.same, Measure.restrict_add_restrict_compl h]
    have he : cutChanges P T A i = leftChanges Q (i.l, i.r, i.l) := by
      change T i.l - T i.r = Q i.l i.l - Q i.r i.l
      rw [hSelf, hAlt]
    rw [he]
    exact CountablyGeneratedAC.generator _ _
  · rintro ⟨x, x', y⟩
    let i : CutPairs P A := ⟨cutPasting hF hA x y, cutPasting hF hA x' y,
      (cutPasting_right hF hA x y).trans (cutPasting_right hF hA x' y).symm⟩
    change CountablyGeneratedAC (cutChanges P T A) (cutChanges P T A i)
    exact CountablyGeneratedAC.generator _ _

/-- The preceding arbitrary-base rectangle theorem discharges the
countable-join mass premise in the actual fixed-marginal pasting model. -/
theorem cutMassReadout_of_branching_isometry {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)] [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ ρ η : Y, overlapDistance (T ρ) (T η) = overlapDistance (P ρ) (P η))
    (hMass : ∀ ρ, T ρ univ = P ρ univ)
    (hb : CommonBaseMarginal b P) (hs : SingularRowsOnCuts b P) : CutMassReadout b P T := by
  intro A hA ρ
  have h : MeasurableSet A := b.below _ hA
  let Q (x y : Y) := T (cutPasting hF hA x y)
  have : ∀ x y, IsFiniteMeasure (Q x y) := fun _ _ => inferInstance
  have hrect : EveryRectangleMetric Q := by
    intro x x' y y'
    simp [Q, hT, overlapDistance_pasting hF hA, overlapDistance_self]
    exact ⟨add_comm _ _, add_comm _ _⟩
  have hM (x y : Y) : Q x y univ = P ρ A + P ρ Aᶜ := by
    simp only [Q, hMass, cutPasting_eq hF hA x y, Measure.add_apply,
      Measure.restrict_apply_univ, hb A hA x ρ, hb Aᶜ hA.compl y ρ]
  obtain ⟨l, l', hl⟩ := hs A hA
  obtain ⟨r, r', hr⟩ := hs Aᶜ hA.compl
  have hl' : ∃ x x' y, overlapDistance (Q x y) (Q x' y) = (P ρ A).toReal := by
    refine ⟨l,l',ρ,?_⟩
    change overlapDistance (T (cutPasting hF hA l ρ)) (T (cutPasting hF hA l' ρ)) = _
    rw [hT, overlapDistance_pasting hF hA, overlapDistance_self, add_zero]
    unfold overlapDistance
    rw [hl.disjoint.eq_bot, Measure.restrict_apply_univ, hb A hA l ρ]
    simp [show (⊥ : Measure X) = 0 from rfl]
  have hr' : ∃ x y y', overlapDistance (Q x y) (Q x y') = (P ρ Aᶜ).toReal := by
    refine ⟨ρ,r,r',?_⟩
    change overlapDistance (T (cutPasting hF hA ρ r)) (T (cutPasting hF hA ρ r')) = _
    rw [hT, overlapDistance_pasting hF hA, overlapDistance_self, zero_add]
    unfold overlapDistance
    rw [hr.disjoint.eq_bot, Measure.restrict_apply_univ, hb Aᶜ hA.compl r ρ]
    simp [show (⊥ : Measure X) = 0 from rfl]
  have self : Q ρ ρ = T ρ := images_eq_of_law_eq P T hT
    ((cutPasting_eq hF hA ρ ρ).trans (Measure.restrict_add_restrict_compl h))
  have he := recoveredCut_same_left_family hF T hT hA (T ρ)
  change finiteBandPart (cutChanges P T A) (T ρ) = finiteBandPart (leftChanges Q) (T ρ) at he
  rw [he]
  have hc {v w : Measure Ω} [IsFiniteMeasure v] [IsFiniteMeasure w] (hvw : v = w) :
      finiteBandPart (leftChanges Q) v = finiteBandPart (leftChanges Q) w := by subst w; rfl
  exact (congrArg (fun ν : Measure Ω => ν univ) (hc self)).symm.trans
    (rectangle_unmarked_exact_cut_partition_of_distances Q hrect _ _ hM hl' hr' ρ ρ).1

/-- Literal countable joins under the book's physical branching input,
not an abstract assumption about all output cuts. -/
theorem recoveredCut_countable_join_of_branching_isometry {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)] [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ ρ η : Y, overlapDistance (T ρ) (T η) = overlapDistance (P ρ) (P η))
    (hMass : ∀ ρ, T ρ univ = P ρ univ)
    (hb : CommonBaseMarginal b P) (hs : SingularRowsOnCuts b P)
    (E : ℕ → Set X) (hE : ∀ n, MeasurableSet[b.sigma] (E n))
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (cutChanges P T (⋃ n, E n)) μ =
      finiteBandPart (countableCutChanges P T E) μ :=
  recoveredCut_countable_join hF T (cutMassReadout_of_branching_isometry hF T hT hMass hb hs) E hE μ

/-- The Boolean unit is the image band, not the entire ambient cone. -/
theorem recoveredCut_univ_eq_imageBand {b : BaseSigma X} (T : Y → Measure Ω)
    [∀ a, IsFiniteMeasure (T a)] (hm : CutMassReadout b P T)
    (hMass : ∀ ρ, T ρ univ = P ρ univ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (cutChanges P T univ) μ = finiteBandPart T μ := by
  let H := cutChanges P T univ
  have hH (j : CutPairs P univ) : CountablyGeneratedAC T (H j) :=
    (CountablyGeneratedAC.generator T j.l).mono Measure.sub_le
  refine finiteBandPart_global_eq_of_agree_on_generators H T T hH
    (CountablyGeneratedAC.generator T) ?_ μ
  intro i
  have : IsFiniteMeasure (finiteBandPart H (T i)) := isFiniteMeasure_of_le _ (finiteBandPart_le _ _)
  have he : finiteBandPart H (T i) = T i :=
    Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_le H (T i))
      ((hm univ MeasurableSet.univ i).trans (hMass i).symm)
  have ht : finiteBandPart T (T i) = T i := le_antisymm (finiteBandPart_le T _)
    (finiteBandPart_greatest T (CountablyGeneratedAC.generator T i) le_rfl)
  exact he.trans ht.symm

#print axioms recoveredCut_countable_join_of_branching_isometry
#print axioms recoveredCut_univ_eq_imageBand

#print axioms cutMassReadout_of_branching_isometry
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {Ω X Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Y → Measure X}

/-- Intrinsic law-level projection. Its characterization does not choose
a simultaneous spatial band carrier. -/
noncomputable def recoveredBandProjection (G : I → Measure Ω) (μ : Measure Ω) : Measure Ω :=
  sSup {ν | ν ≤ μ ∧ CountablyGeneratedAC G ν}

theorem recoveredBandProjection_eq (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    recoveredBandProjection G μ = finiteBandPart G μ := by
  unfold recoveredBandProjection
  exact le_antisymm
    (sSup_le (fun _ h => finiteBandPart_greatest G h.2 h.1))
    (le_sSup (show finiteBandPart G μ ∈ {ν | ν ≤ μ ∧ CountablyGeneratedAC G ν} from
      ⟨finiteBandPart_le G μ, finiteBandPart_mem G μ⟩))

/-- Disjoint admitted cuts add as global positive projections for any
unmarked isometry of a pasting family. -/
theorem bandCuts_disjoint_add_of_isometry {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)] [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ ρ η : Y, overlapDistance (T ρ) (T η) = overlapDistance (P ρ) (P η))
    {A B : Set X} (hA : MeasurableSet[b.sigma] A) (hB : MeasurableSet[b.sigma] B)
    (hd : Disjoint A B) (μ : Measure Ω) [IsFiniteMeasure μ] :
    recoveredBandProjection (cutChanges P T (A ∪ B)) μ =
      recoveredBandProjection (cutChanges P T A) μ + recoveredBandProjection (cutChanges P T B) μ := by
  simp only [recoveredBandProjection_eq]
  exact recoveredCut_disjoint_add P hF T (complementaryCutSingular_of_isometry hF T hT) hA hB hd μ

/-- Countable joins at the literal branching/fixed-base hypotheses:
the measure-level operators agree on all finite host inputs. -/
theorem bandCuts_countable_join_of_isometry {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ a, IsFiniteMeasure (T a)] [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ ρ η : Y, overlapDistance (T ρ) (T η) = overlapDistance (P ρ) (P η))
    (hMass : ∀ ρ, T ρ univ = P ρ univ)
    (hb : CommonBaseMarginal b P) (hs : SingularRowsOnCuts b P)
    (E : ℕ → Set X) (hE : ∀ n, MeasurableSet[b.sigma] (E n))
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    recoveredBandProjection (cutChanges P T (⋃ n, E n)) μ =
      recoveredBandProjection (countableCutChanges P T E) μ := by
  simp only [recoveredBandProjection_eq]
  exact recoveredCut_countable_join_of_branching_isometry hF T hT hMass hb hs E hE μ

#print axioms bandCuts_disjoint_add_of_isometry
#print axioms bandCuts_countable_join_of_isometry
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {Ω X Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Y → Measure X}

private theorem restrict_compl_eq_restrict_inter_of_null_sdiff
    (μ : Measure X) {A B : Set X} (h : μ (A \ B) = 0) :
    μ.restrict Bᶜ = μ.restrict (Bᶜ ∩ Aᶜ) := by
  apply Measure.restrict_congr_set
  have he : Bᶜ ∩ Aᶜ = Bᶜ \ (A \ B) := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
    tauto
  rw [he]
  exact (sdiff_null_ae_eq_self h).symm

theorem CutPairs.off_essential_subset {A B : Set X} (hB : MeasurableSet B) (q : CutPairs P A)
    (hl : (P q.l) (A \ B) = 0) (hr : (P q.r) (A \ B) = 0) :
    (P q.l).restrict Bᶜ = (P q.r).restrict Bᶜ := by
  calc
    _ = (P q.l).restrict (Bᶜ ∩ Aᶜ) := restrict_compl_eq_restrict_inter_of_null_sdiff _ hl
    _ = ((P q.l).restrict Aᶜ).restrict Bᶜ := (Measure.restrict_restrict hB.compl).symm
    _ = ((P q.r).restrict Aᶜ).restrict Bᶜ := congrArg (fun μ : Measure X => μ.restrict Bᶜ) q.same
    _ = (P q.r).restrict (Bᶜ ∩ Aᶜ) := Measure.restrict_restrict hB.compl
    _ = _ := (restrict_compl_eq_restrict_inter_of_null_sdiff _ hr).symm

theorem cutChanges_generator_of_essential_subset {b : BaseSigma X}
    (hb : CommonBaseMarginal b P) (p₀ : Y) (T : Y → Measure Ω)
    {A B : Set X} (hA : MeasurableSet[b.sigma] A) (hB : MeasurableSet[b.sigma] B)
    (hAB : (P p₀) (A \ B) = 0) (q : CutPairs P A) :
    CountablyGeneratedAC (cutChanges P T B) (cutChanges P T A q) := by
  have he : (P q.l).restrict Bᶜ = (P q.r).restrict Bᶜ :=
    q.off_essential_subset (b.below _ hB)
      ((hb (A \ B) (hA.diff hB) q.l p₀).trans hAB)
      ((hb (A \ B) (hA.diff hB) q.r p₀).trans hAB)
  let s : CutPairs P B := ⟨q.l, q.r, he⟩
  change CountablyGeneratedAC (cutChanges P T B) (cutChanges P T B s)
  exact CountablyGeneratedAC.generator _ _

theorem recoveredCut_eq_of_equal_mod_base_null {b : BaseSigma X}
    (hb : CommonBaseMarginal b P) (p₀ : Y) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (T y)] {A B : Set X}
    (hA : MeasurableSet[b.sigma] A) (hB : MeasurableSet[b.sigma] B)
    (hAB : (P p₀) (A \ B) = 0) (hBA : (P p₀) (B \ A) = 0)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (cutChanges P T A) μ = finiteBandPart (cutChanges P T B) μ :=
  finiteBandPart_eq_family _ _ (cutChanges_generator_of_essential_subset hb p₀ T hA hB hAB)
    (cutChanges_generator_of_essential_subset hb p₀ T hB hA hBA) μ

/-- The arbitrary joined family of cut changes; only test-relative
countable control is asserted, not a common countable subfamily globally. -/
noncomputable def familyCutChanges (P : Y → Measure X) (T : Y → Measure Ω) (E : I → Set X)
    (i : Σ j : I, CutPairs P (E j)) : Measure Ω := cutChanges P T (E i.1) i.2

instance (P : Y → Measure X) (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)]
    (E : I → Set X) (i : Σ j : I, CutPairs P (E j)) :
    IsFiniteMeasure (familyCutChanges P T E i) :=
  inferInstanceAs (IsFiniteMeasure (cutChanges P T (E i.1) i.2))

theorem emptyCut_projection_zero {b : BaseSigma X} (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (T y)] (hm : CutMassReadout b P T)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (cutChanges P T ∅) μ = 0 := by
  apply finiteBandPart_eq_zero_of_singular
  intro j
  have hl : cutChanges P T ∅ j ≤ T j.l := Measure.sub_le
  have hle := finiteBandPart_greatest (cutChanges P T ∅) (CountablyGeneratedAC.generator _ j) hl
  have hempty : MeasurableSet[b.sigma] (∅ : Set X) := @MeasurableSet.empty X b.sigma
  have hz : cutChanges P T ∅ j univ = 0 := nonpos_iff_eq_zero.mp
    ((hle univ).trans_eq (by rw [hm ∅ hempty j.l, measure_empty]))
  rw [Measure.measure_univ_eq_zero.mp hz]
  exact Measure.MutuallySingular.zero_right

/-- Each arbitrary essential base join has a countable representative,
and its recovered projection is the joint band of *all* of its cuts,
on every finite host input. -/
theorem recoveredCut_arbitrary_essential_join {b : BaseSigma X}
    (hF : PastingsClosed b P) (hb : CommonBaseMarginal b P) (p₀ : Y)
    [IsFiniteMeasure (P p₀)] (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)]
    (hm : CutMassReadout b P T) (E : I → Set X) (hE : ∀ i, MeasurableSet[b.sigma] (E i)) :
    ∃ J : Set I, J.Countable ∧
      let U := ⋃ j : J, E j
      MeasurableSet[b.sigma] U ∧
      (∀ i, (P p₀) (E i \ U) = 0) ∧
      (∀ V : Set X, (∀ i, (P p₀) (E i \ V) = 0) → (P p₀) (U \ V) = 0) ∧
      ∀ (μ : Measure Ω) [IsFiniteMeasure μ],
        finiteBandPart (cutChanges P T U) μ = finiteBandPart (familyCutChanges P T E) μ := by
  classical
  obtain ⟨J, hJ, hU⟩ :=
    finiteMeasure_countable_essential_cover (P p₀) E (fun i => b.below _ (hE i))
  let U := ⋃ j : J, E j
  have : Countable J := hJ.to_subtype
  have hUm : MeasurableSet[b.sigma] U := MeasurableSet.iUnion (fun i => hE i)
  refine ⟨J, hJ, hUm, hU, ?_, ?_⟩
  · intro V hV
    rw [iUnion_sdiff]
    exact measure_iUnion_null (fun j => hV j)
  · intro μ inst
    change finiteBandPart (cutChanges P T U) μ = finiteBandPart (familyCutChanges P T E) μ
    apply le_antisymm
    · by_cases hJn : J.Nonempty
      · obtain ⟨f, hf⟩ := hJ.exists_eq_range hJn
        have he : U = ⋃ n, E (f n) := by
          ext x
          constructor
          · intro hx
            obtain ⟨j, hj⟩ := mem_iUnion.mp hx
            obtain ⟨n, hn⟩ := (show (↑j : I) ∈ range f from hf ▸ j.2)
            exact mem_iUnion.mpr ⟨n, hn ▸ hj⟩
          · intro hx
            obtain ⟨n, hn⟩ := mem_iUnion.mp hx
            have hfn : f n ∈ J := hf.symm ▸ mem_range_self n
            exact mem_iUnion.mpr ⟨⟨f n,hfn⟩, hn⟩
        have hp := congrArg (fun B : Set X => finiteBandPart (cutChanges P T B) μ) he
        refine hp.trans_le ((recoveredCut_countable_join hF T hm (E ∘ f) (fun n => hE (f n)) μ).trans_le ?_)
        apply finiteBandPart_mono_family
        intro j
        exact CountablyGeneratedAC.generator (familyCutChanges P T E) ⟨f j.1, j.2⟩
      · have he : U = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨j, _⟩ := mem_iUnion.mp hx
          exact hJn ⟨j.1,j.2⟩
        have hp := congrArg (fun B : Set X => finiteBandPart (cutChanges P T B) μ) he
        exact hp.trans_le ((emptyCut_projection_zero T hm μ).trans_le (Measure.zero_le _))
    · apply finiteBandPart_mono_family
      intro j
      exact cutChanges_generator_of_essential_subset hb p₀ T (hE j.1) hUm (hU j.1) j.2

#print axioms recoveredCut_eq_of_equal_mod_base_null
#print axioms recoveredCut_arbitrary_essential_join

end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {Ω I K : Type*} [MeasurableSpace Ω]

theorem CountablyGeneratedAC.sum {G : I → Measure Ω} {m : K → Measure Ω}
    [Countable K] (hm : ∀ i, CountablyGeneratedAC G (m i)) :
    CountablyGeneratedAC G (Measure.sum m) := by
  choose J hJ hAC using hm
  let U := ⋃ n, J n
  have hU : U.Countable := countable_iUnion hJ
  refine ⟨U, hU, Measure.absolutelyContinuous_sum_left (fun k => ?_)⟩
  apply (hAC k).trans
  apply Measure.absolutelyContinuous_sum_left
  intro i
  exact (Measure.le_sum (fun j : U => G j) ⟨i, mem_iUnion.mpr ⟨k, i.2⟩⟩).absolutelyContinuous

/-- Countably many disjoint generated bands add globally as actual
measures. Carrier witnesses are chosen only relative to the test law. -/
theorem finiteBandPart_countable_disjoint_sum {J : K → Type*} [Countable K]
    (G : (i : K) → J i → Measure Ω)
    [∀ i j, IsFiniteMeasure (G i j)] [∀ k : Sigma J, IsFiniteMeasure (G k.1 k.2)]
    (h : ∀ ⦃i j : K⦄, i ≠ j → ∀ x y, G i x ⟂ₘ G j y)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (fun k : Sigma J => G k.1 k.2) μ =
      Measure.sum (fun i => finiteBandPart (G i) μ) := by
  let C (i : K) := bandCarrier (G i) μ
  let U := ⋃ i, C i
  let F (k : Sigma J) := G k.1 k.2
  have hC : ∀ i, MeasurableSet (C i) := fun i => bandCarrier_measurable (G i) μ
  have hU : MeasurableSet U := MeasurableSet.iUnion hC
  have hd : Pairwise (Function.onFun (AEDisjoint μ) C) := by
    intro i j hij
    change μ (C i ∩ C j) = 0
    have hl : μ.restrict (C i ∩ C j) ≤ finiteBandPart (G i) μ :=
      Measure.restrict_mono_set μ inter_subset_left
    have hr : μ.restrict (C i ∩ C j) ≤ finiteBandPart (G j) μ :=
      Measure.restrict_mono_set μ inter_subset_right
    have hz := (Measure.MutuallySingular.self_iff _).mp
      ((finiteBandParts_singular (G i) (G j) (h hij) μ μ).mono hl hr)
    simpa using congrArg (fun η : Measure Ω => η univ) hz
  have hsum : μ.restrict U = Measure.sum (fun i => finiteBandPart (G i) μ) :=
    Measure.restrict_iUnion_ae hd (fun i => (hC i).nullMeasurableSet)
  rw [← hsum]
  refine finiteBandPart_eq_of_split F (Measure.restrict_add_restrict_compl hU) ?_ ?_
  · rw [hsum]
    exact CountablyGeneratedAC.sum (fun i => (finiteBandPart_mem (G i) μ).of_generators
      (fun j => CountablyGeneratedAC.generator F ⟨i,j⟩))
  · intro k
    exact (finiteBandRest_singular (G k.1) μ k.2).mono
      (Measure.restrict_mono_set μ (compl_subset_compl.mpr (subset_iUnion C k.1))) le_rfl

#print axioms finiteBandPart_countable_disjoint_sum
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Y → Measure X}

theorem recoveredCut_countable_disjoint_add {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)] (hm : CutMassReadout b P T)
    (hs : ComplementaryCutSingular b P T)
    (E : ℕ → Set X) (hE : ∀ i, MeasurableSet[b.sigma] (E i))
    (hd : Pairwise (Function.onFun Disjoint E)) (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (cutChanges P T (⋃ i, E i)) μ =
      Measure.sum (fun i => finiteBandPart (cutChanges P T (E i)) μ) := by
  rw [recoveredCut_countable_join hF T hm E hE]
  exact finiteBandPart_countable_disjoint_sum (fun i => cutChanges P T (E i))
    (fun i j hij => cutChanges_disjoint hs (hE i) (hd hij)) μ

/-- Decoder on the admitted base σ-field, constructed as an actual
countably additive measure, with no spatial readout assumed. -/
noncomputable def admittedBaseReadout {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)] (hm : CutMassReadout b P T)
    (hs : ComplementaryCutSingular b P T) (μ : Measure Ω) [IsFiniteMeasure μ] :
    @Measure X b.sigma := by
  refine @Measure.ofMeasurable X b.sigma
    (fun A _ => finiteBandPart (cutChanges P T A) μ univ) ?_ ?_
  · rw [emptyCut_projection_zero T hm μ]
    simp
  · intro E hE hd
    rw [recoveredCut_countable_disjoint_add hF T hm hs E hE hd μ]
    exact Measure.sum_apply _ MeasurableSet.univ

theorem admittedBaseReadout_apply {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)] (hm : CutMassReadout b P T)
    (hs : ComplementaryCutSingular b P T) (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Set X) (hA : MeasurableSet[b.sigma] A) :
    admittedBaseReadout hF T hm hs μ A = finiteBandPart (cutChanges P T A) μ univ :=
  @Measure.ofMeasurable_apply X b.sigma _ _ _ A hA

theorem admittedBaseReadout_add {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)] (hm : CutMassReadout b P T)
    (hs : ComplementaryCutSingular b P T) (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    admittedBaseReadout hF T hm hs (μ + ν) =
      admittedBaseReadout hF T hm hs μ + admittedBaseReadout hF T hm hs ν := by
  apply @Measure.ext X b.sigma
  intro A hA
  simp only [Measure.add_apply, admittedBaseReadout_apply hF T hm hs _ A hA,
    finiteBandPart_add]

theorem admittedBaseReadout_smul {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)] (hm : CutMassReadout b P T)
    (hs : ComplementaryCutSingular b P T) (μ : Measure Ω) [IsFiniteMeasure μ] (c : NNReal) :
    admittedBaseReadout hF T hm hs (c • μ) = c • admittedBaseReadout hF T hm hs μ := by
  apply @Measure.ext X b.sigma
  intro A hA
  simp only [Measure.smul_apply, admittedBaseReadout_apply hF T hm hs _ A hA,
    finiteBandPart_smul_nnreal]

theorem admittedBaseReadout_recovers {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)] (hm : CutMassReadout b P T)
    (hs : ComplementaryCutSingular b P T) (y : Y) (A : Set X) (hA : MeasurableSet[b.sigma] A) :
    admittedBaseReadout hF T hm hs (T y) A = P y A :=
  (admittedBaseReadout_apply hF T hm hs _ A hA).trans (hm A hA y)

theorem admittedBaseReadout_mass_of_image_band {b : BaseSigma X} (hF : PastingsClosed b P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)] (hm : CutMassReadout b P T)
    (hMass : ∀ ρ, T ρ univ = P ρ univ) (hs : ComplementaryCutSingular b P T)
    (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : CountablyGeneratedAC T μ) :
    admittedBaseReadout hF T hm hs μ univ = μ univ := by
  have hU : MeasurableSet[b.sigma] (univ : Set X) := @MeasurableSet.univ X b.sigma
  rw [admittedBaseReadout_apply hF T hm hs _ _ hU, recoveredCut_univ_eq_imageBand T hm hMass μ]
  exact congrArg (fun η : Measure Ω => η univ)
    (le_antisymm (finiteBandPart_le T μ) (finiteBandPart_greatest T hμ le_rfl))

#print axioms recoveredCut_countable_disjoint_add
#print axioms admittedBaseReadout_add
#print axioms admittedBaseReadout_smul
#print axioms admittedBaseReadout_recovers
#print axioms admittedBaseReadout_mass_of_image_band
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {Ω X Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Y → Measure X}

/-- Arbitrary essential joins with a concrete countable representative
and equality of global positive cut projections. -/
theorem bandCuts_arbitrary_essential_join {b : BaseSigma X}
    (hF : PastingsClosed b P) (T : Y → Measure Ω)
    [∀ a, IsFiniteMeasure (T a)] [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ ρ η : Y, overlapDistance (T ρ) (T η) = overlapDistance (P ρ) (P η))
    (hMass : ∀ ρ, T ρ univ = P ρ univ)
    (hb : CommonBaseMarginal b P) (hs : SingularRowsOnCuts b P) (p₀ : Y)
    (E : I → Set X) (hE : ∀ i, MeasurableSet[b.sigma] (E i)) :
    ∃ J : Set I, J.Countable ∧
      let U := ⋃ j : J, E j
      MeasurableSet[b.sigma] U ∧
      (∀ i, (P p₀) (E i \ U) = 0) ∧
      (∀ V : Set X, (∀ i, (P p₀) (E i \ V) = 0) → (P p₀) (U \ V) = 0) ∧
      ∀ (μ : Measure Ω) [IsFiniteMeasure μ],
        recoveredBandProjection (cutChanges P T U) μ = recoveredBandProjection (familyCutChanges P T E) μ := by
  obtain ⟨J, hJ, h₀, h₁, h₂, hP⟩ := recoveredCut_arbitrary_essential_join hF hb p₀ T
    (cutMassReadout_of_branching_isometry hF T hT hMass hb hs) E hE
  exact ⟨J, hJ, h₀, h₁, h₂, fun μ inst => by simpa only [recoveredBandProjection_eq] using hP μ⟩

/-- The exact decoder on the admitted base: genuine output measures, a
positive linear channel on finite host laws, and preservation on the image band.
This is the base-coordinate precursor, not the full extension decoder. -/
theorem exists_admitted_base_decoder {b : BaseSigma X}
    (hF : PastingsClosed b P) (T : Y → Measure Ω)
    [∀ a, IsFiniteMeasure (T a)] [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ ρ η : Y, overlapDistance (T ρ) (T η) = overlapDistance (P ρ) (P η))
    (hMass : ∀ ρ, T ρ univ = P ρ univ)
    (hb : CommonBaseMarginal b P) (hs : SingularRowsOnCuts b P) :
    ∃ D : Measure Ω → @Measure X b.sigma,
      (∀ (μ : Measure Ω) [IsFiniteMeasure μ] (A : Set X), MeasurableSet[b.sigma] A →
        D μ A = recoveredBandProjection (cutChanges P T A) μ univ) ∧
      (∀ (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν], D (μ + ν) = D μ + D ν) ∧
      (∀ (μ : Measure Ω) [IsFiniteMeasure μ] (c : NNReal), D (c • μ) = c • D μ) ∧
      (∀ (μ : Measure Ω) [IsFiniteMeasure μ], CountablyGeneratedAC T μ → D μ univ = μ univ) ∧
      (∀ (y : Y) (A : Set X), MeasurableSet[b.sigma] A → D (T y) A = (P y) A) := by
  classical
  let hm := cutMassReadout_of_branching_isometry hF T hT hMass hb hs
  let hc := complementaryCutSingular_of_isometry hF T hT
  let D (μ : Measure Ω) : @Measure X b.sigma :=
    if h : IsFiniteMeasure μ then
      letI := h
      admittedBaseReadout hF T hm hc μ
    else 0
  have he (μ : Measure Ω) [inst : IsFiniteMeasure μ] :
      D μ = admittedBaseReadout hF T hm hc μ := by simp [D, inst]
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ _ A hA
    rw [he, admittedBaseReadout_apply hF T hm hc μ A hA, recoveredBandProjection_eq]
  · intro μ ν _ _
    simp only [he, admittedBaseReadout_add]
  · intro μ _ c
    simp only [he, admittedBaseReadout_smul]
  · intro μ _ hμ
    rw [he]
    exact admittedBaseReadout_mass_of_image_band hF T hm hMass hc μ hμ
  · intro y A hA
    rw [he]
    exact admittedBaseReadout_recovers hF T hm hc y A hA

#print axioms bandCuts_arbitrary_essential_join
#print axioms exists_admitted_base_decoder
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]

/-- A base density may be pulled back before reweighting, without any
disintegration hypothesis on the spaces. -/
theorem map_withDensity_pullback (v : Measure X) {p : X → B} (hp : Measurable p)
    {f : B → ℝ≥0∞} (hf : Measurable f) :
    (v.withDensity (f ∘ p)).map p = (v.map p).withDensity f := by
  ext A hA
  rw [Measure.map_apply hp hA, withDensity_apply _ (hp hA), withDensity_apply _ hA]
  exact (setLIntegral_map hA hf hp).symm

/-- Clipping the base RN derivative fixes its representative pointwise
between zero and one, without changing the original marginal. -/
noncomputable def clippedBaseDensity (v : Measure X) (p : X → B) (m : Measure B) : B → ℝ≥0∞ :=
  fun b => (v.map p).rnDeriv m b ⊓ 1

theorem clippedBaseDensity_measurable (v : Measure X) (p : X → B) (m : Measure B) :
    Measurable (clippedBaseDensity v p m) :=
  (Measure.measurable_rnDeriv _ _).inf measurable_const

noncomputable def partialRowPatch (v : Measure X) (p : X → B) (m : Measure B) : Set B :=
  {b | 0 < clippedBaseDensity v p m b}

noncomputable def normalizedPartialRow (v : Measure X) (p : X → B) (m : Measure B) : Measure X :=
  v.withDensity (fun x => (clippedBaseDensity v p m (p x))⁻¹)

theorem partialRowPatch_measurable (v : Measure X) (p : X → B) (m : Measure B) :
    MeasurableSet (partialRowPatch v p m) :=
  measurableSet_lt measurable_const (clippedBaseDensity_measurable v p m)

private theorem clippedBaseDensity_ae_eq {v : Measure X} {p : X → B} {m : Measure B}
    [IsFiniteMeasure m] (h : v.map p ≤ m) :
    clippedBaseDensity v p m =ᵐ[m] (v.map p).rnDeriv m := by
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with b hb
  exact inf_eq_left.mpr hb

private theorem clippedBaseDensity_marginal {v : Measure X} {p : X → B} (_hp : Measurable p)
    {m : Measure B} [IsFiniteMeasure v] [IsFiniteMeasure m] (h : v.map p ≤ m) :
    m.withDensity (clippedBaseDensity v p m) = v.map p := by
  have : IsFiniteMeasure (v.map p) := isFiniteMeasure_of_le _ h
  exact (withDensity_congr_ae (clippedBaseDensity_ae_eq h)).trans
    (Measure.withDensity_rnDeriv_eq _ _ h.absolutelyContinuous)

/-- Normalizing the base RN density gives exactly the original base
measure restricted to its live patch; the row is zero elsewhere. -/
theorem normalizedPartialRow_map {v : Measure X} {p : X → B} (hp : Measurable p)
    {m : Measure B} [IsFiniteMeasure v] [IsFiniteMeasure m] (h : v.map p ≤ m) :
    (normalizedPartialRow v p m).map p = m.restrict (partialRowPatch v p m) := by
  let a := clippedBaseDensity v p m
  let A := partialRowPatch v p m
  have ha : Measurable a := clippedBaseDensity_measurable v p m
  have hA : MeasurableSet A := partialRowPatch_measurable v p m
  have hm : m.withDensity a = v.map p := clippedBaseDensity_marginal hp h
  have hind (x : B) : a x * (a x)⁻¹ = A.indicator 1 x := by
    by_cases hx : 0 < a x
    · have ht : a x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (inf_le_right : a x ≤ 1)
      rw [ENNReal.mul_inv_cancel hx.ne' ht]
      rw [indicator_of_mem (show x ∈ A from hx), Pi.one_apply]
    · have hz : a x = 0 := le_antisymm (le_of_not_gt hx) bot_le
      rw [hz, zero_mul, indicator_of_notMem (show x ∉ A from hx)]
  calc
    _ = (v.map p).withDensity (fun x => (a x)⁻¹) :=
      map_withDensity_pullback v hp ha.inv
    _ = (m.withDensity a).withDensity (fun x => (a x)⁻¹) := by rw [hm]
    _ = m.withDensity (fun x => a x * (a x)⁻¹) := (withDensity_mul m ha ha.inv).symm
    _ = m.restrict A := by
      simp only [hind, withDensity_indicator_one hA]

theorem normalizedPartialRow_absolutelyContinuous (v : Measure X) (p : X → B) (m : Measure B) :
    normalizedPartialRow v p m ≪ v := withDensity_absolutelyContinuous _ _

theorem normalizedPartialRow_finite {v : Measure X} {p : X → B} (hp : Measurable p)
    {m : Measure B} [IsFiniteMeasure v] [IsFiniteMeasure m] (h : v.map p ≤ m) :
    IsFiniteMeasure (normalizedPartialRow v p m) := by
  refine ⟨?_⟩
  rw [← preimage_univ (f := p), ← Measure.map_apply hp MeasurableSet.univ, normalizedPartialRow_map hp h]
  exact measure_lt_top _ _

/-- No loss of the original row fragment: multiplication back by the
base density recovers the fragment exactly. -/
theorem normalizedPartialRow_recover {v : Measure X} {p : X → B} (hp : Measurable p)
    {m : Measure B} [IsFiniteMeasure v] [IsFiniteMeasure m] (h : v.map p ≤ m) :
    (normalizedPartialRow v p m).withDensity (clippedBaseDensity v p m ∘ p) = v := by
  let a := clippedBaseDensity v p m
  have ha : Measurable a := clippedBaseDensity_measurable v p m
  have : IsFiniteMeasure (v.map p) := isFiniteMeasure_of_le _ h
  have hpos : ∀ᵐ x ∂v.map p, 0 < a x := by
    filter_upwards [Measure.rnDeriv_pos (μ := v.map p) (ν := m) h.absolutelyContinuous] with x hx
    exact lt_min hx zero_lt_one
  have hmap : ∀ᵐ x ∂v, 0 < a (p x) :=
    (ae_map_iff hp.aemeasurable (measurableSet_lt measurable_const ha)).mp hpos
  change (v.withDensity ((a ∘ p)⁻¹)).withDensity (a ∘ p) = v
  calc
    _ = v.withDensity ((a ∘ p)⁻¹ * (a ∘ p)) := (withDensity_mul v (ha.comp hp).inv (ha.comp hp)).symm
    _ = v.withDensity 1 := by
      apply withDensity_congr_ae
      filter_upwards [hmap] with x hx
      have hn : a (p x) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (inf_le_right : a (p x) ≤ 1)
      exact ENNReal.inv_mul_cancel hx.ne' hn
    _ = v := withDensity_one

theorem le_normalizedPartialRow {v : Measure X} {p : X → B} (hp : Measurable p)
    {m : Measure B} [IsFiniteMeasure v] [IsFiniteMeasure m] (h : v.map p ≤ m) :
    v ≤ normalizedPartialRow v p m := by
  have he := normalizedPartialRow_recover hp h
  calc
    _ = (normalizedPartialRow v p m).withDensity (clippedBaseDensity v p m ∘ p) := he.symm
    _ ≤ (normalizedPartialRow v p m).withDensity 1 :=
      withDensity_mono (ae_of_all _ (fun _ => inf_le_right))
    _ = _ := withDensity_one

#print axioms normalizedPartialRow_map
#print axioms normalizedPartialRow_recover
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]

private theorem dominated_by_left_of_singular_right {a b c : Measure X}
    (hle : a ≤ b + c) (hs : a ⟂ₘ c) : a ≤ b := by
  obtain ⟨E, hE, ha, hc⟩ := hs
  have hr : a.restrict Eᶜ = a := by
    have e := Measure.restrict_add_restrict_compl (μ := a) hE
    rwa [Measure.restrict_zero_set ha, zero_add] at e
  calc
    _ = a.restrict Eᶜ := hr.symm
    _ ≤ (b + c).restrict Eᶜ := Measure.restrict_mono_measure hle _
    _ = b.restrict Eᶜ := by rw [Measure.restrict_add, Measure.restrict_zero_set hc, add_zero]
    _ ≤ b := Measure.restrict_le_self

theorem normalizedPartialRow_null_off {v : Measure X} {p : X → B} (hp : Measurable p)
    {m : Measure B} [IsFiniteMeasure v] [IsFiniteMeasure m] (h : v.map p ≤ m) :
    normalizedPartialRow v p m (p ⁻¹' (partialRowPatch v p m)ᶜ) = 0 := by
  have hA := partialRowPatch_measurable v p m
  rw [← Measure.map_apply hp hA.compl, normalizedPartialRow_map hp h,
    Measure.restrict_apply' hA, compl_inter_self, measure_empty]

/-- The normalized restricted row and the original lift meet in exactly
the projected fragment, using only mutual singularity of the remainder. -/
theorem normalizedPartialRow_meet {v w ρ : Measure X} {p : X → B} (hp : Measurable p)
    {m : Measure B} [IsFiniteMeasure v] [IsFiniteMeasure m] (h : v.map p ≤ m)
    (hρ : v + w = ρ) (hs : v ⟂ₘ w) :
    ρ.restrict (p ⁻¹' partialRowPatch v p m) ⊓ normalizedPartialRow v p m = v := by
  let r := normalizedPartialRow v p m
  let C := p ⁻¹' partialRowPatch v p m
  have hC : MeasurableSet C := hp (partialRowPatch_measurable v p m)
  have hvr : v ≤ r := le_normalizedPartialRow hp h
  have hvρ : v ≤ ρ := (Measure.le_add_right le_rfl).trans_eq hρ
  have hz : v Cᶜ = 0 := nonpos_iff_eq_zero.mp
    ((hvr Cᶜ).trans_eq (normalizedPartialRow_null_off hp h))
  have hvC : v.restrict C = v := by
    have e := Measure.restrict_add_restrict_compl (μ := v) hC
    rwa [Measure.restrict_zero_set hz, add_zero] at e
  apply le_antisymm
  · exact dominated_by_left_of_singular_right
      ((inf_le_left.trans Measure.restrict_le_self).trans_eq hρ.symm)
      (hs.mono_ac (inf_le_right.absolutelyContinuous.trans
        (normalizedPartialRow_absolutelyContinuous v p m)) .rfl)
  · exact le_inf (hvC.symm.trans_le (Measure.restrict_mono_measure hvρ _)) hvr

noncomputable def filledPartialRow (v ρ : Measure X) (p : X → B) (m : Measure B) : Measure X :=
  normalizedPartialRow v p m + ρ.restrict (p ⁻¹' (partialRowPatch v p m)ᶜ)

/-- Filling only the complementary patch gives an actual lift in the
same ambient source band, since the whole filled row is AC to the
original lift. -/
theorem normalizedPartialRow_fill {v ρ : Measure X} {p : X → B} (hp : Measurable p)
    {m : Measure B} [IsFiniteMeasure v] [IsFiniteMeasure m] (h : v.map p ≤ m)
    (hle : v ≤ ρ) (hρ : ρ.map p = m) :
    (filledPartialRow v ρ p m).map p = m ∧
    (filledPartialRow v ρ p m).restrict (p ⁻¹' partialRowPatch v p m) =
      normalizedPartialRow v p m ∧
    filledPartialRow v ρ p m ≪ ρ := by
  have hA := partialRowPatch_measurable v p m
  let C := p ⁻¹' partialRowPatch v p m
  have hC : MeasurableSet C := hp hA
  have hNull : normalizedPartialRow v p m Cᶜ = 0 := normalizedPartialRow_null_off hp h
  refine ⟨?_, ?_, ?_⟩
  · rw [filledPartialRow, Measure.map_add _ _ hp, normalizedPartialRow_map hp h,
      ← Measure.restrict_map hp hA.compl, hρ, Measure.restrict_add_restrict_compl hA]
  · change (normalizedPartialRow v p m + ρ.restrict Cᶜ).restrict C = _
    have hr : (normalizedPartialRow v p m).restrict C = normalizedPartialRow v p m := by
      have e := Measure.restrict_add_restrict_compl (μ := normalizedPartialRow v p m) hC
      rwa [Measure.restrict_zero_set hNull, add_zero] at e
    rw [Measure.restrict_add, hr, Measure.restrict_restrict hC,
      inter_compl_self, Measure.restrict_empty, add_zero]
  · exact ((normalizedPartialRow_absolutelyContinuous v p m).trans hle.absolutelyContinuous).add_left
      Measure.restrict_le_self.absolutelyContinuous

#print axioms normalizedPartialRow_meet
#print axioms normalizedPartialRow_fill
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (T y)]

/-- Physical output of a partial row, with no marked observation assumed. -/
noncomputable def partialHostRow (P : Y → Measure X) (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)]
    (A : Set X) (y : Y) : Measure Ω :=
  finiteBandPart (cutChanges P T A) (T y)

instance (P : Y → Measure X) (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)]
    (A : Set X) (y : Y) : IsFiniteMeasure (partialHostRow P T A y) :=
  isFiniteMeasure_of_le (T y) (finiteBandPart_le _ _)

theorem partialHostRow_same_on {b : BaseSigma X} (hs : ComplementaryCutSingular b P T)
    {A : Set X} (hA : MeasurableSet[b.sigma] A) {y z : Y}
    (h : (P y).restrict A = (P z).restrict A) :
    partialHostRow P T A y = partialHostRow P T A z := by
  let q : CutPairs P Aᶜ := ⟨y,z, by simpa only [compl_compl] using h⟩
  let q' : CutPairs P Aᶜ := ⟨z,y, by simpa only [compl_compl] using h.symm⟩
  exact finiteBandPart_eq_of_singular_changes _ (T y) (T z)
    (fun i => (hs A hA i q).symm) (fun i => (hs A hA i q').symm)

private theorem sub_restrict_eq_of_agree_off (u v : Measure X) {A : Set X}
    (hA : MeasurableSet A) (h : u.restrict Aᶜ = v.restrict Aᶜ) :
    u - v = u.restrict A - v.restrict A := by
  calc
    _ = (u-v).restrict A + (u-v).restrict Aᶜ := (Measure.restrict_add_restrict_compl hA).symm
    _ = _ := by
      rw [Measure.restrict_sub_eq_restrict_sub_restrict hA,
        Measure.restrict_sub_eq_restrict_sub_restrict hA.compl, h, Measure.sub_self, add_zero]

private theorem partialHostRow_overlapDistance_off [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    {A : Set X} (hA : MeasurableSet A) (q : CutPairs P A) :
    overlapDistance (partialHostRow P T A q.l) (partialHostRow P T A q.r) =
      overlapDistance ((P q.l).restrict A) ((P q.r).restrict A) := by
  have he : finiteBandPart (cutChanges P T A) (T q.l - T q.r) = T q.l - T q.r :=
    le_antisymm (finiteBandPart_le _ _)
      (finiteBandPart_greatest _ (CountablyGeneratedAC.generator (cutChanges P T A) q) le_rfl)
  calc
    _ = ((partialHostRow P T A q.l - partialHostRow P T A q.r) univ).toReal :=
      overlapDistance_eq_sub_mass _ _
    _ = ((T q.l - T q.r) univ).toReal := by
      change ((finiteBandPart (cutChanges P T A) (T q.l) -
        finiteBandPart (cutChanges P T A) (T q.r)) univ).toReal = _
      rw [← finiteBandPart_sub, he]
    _ = overlapDistance (T q.l) (T q.r) := (overlapDistance_eq_sub_mass _ _).symm
    _ = overlapDistance (P q.l) (P q.r) := hT _ _
    _ = _ := by
      rw [overlapDistance_eq_sub_mass, overlapDistance_eq_sub_mass,
        sub_restrict_eq_of_agree_off _ _ hA q.same]

/-- The earlier recovered cuts preserve the distance of all partial rows
on the same base patch, not just rows already sharing a chosen filling. -/
theorem partialHostRow_overlapDistance {b : BaseSigma X} (hF : PastingsClosed b P)
    (hs : ComplementaryCutSingular b P T) [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    {A : Set X} (hA : MeasurableSet[b.sigma] A) (y z : Y) :
    overlapDistance (partialHostRow P T A y) (partialHostRow P T A z) =
      overlapDistance ((P y).restrict A) ((P z).restrict A) := by
  let q : CutPairs P (A ∪ Aᶜ) := ⟨y,z, by rw [Set.union_compl_self, compl_univ,
    Measure.restrict_empty, Measure.restrict_empty]⟩
  obtain ⟨w, hw, hw'⟩ := exists_cut_union_pasting hF hA hA.compl q
  have hloc : (P w).restrict A = (P z).restrict A := by simpa only [compl_compl] using hw'
  have he := partialHostRow_same_on hs hA hloc
  have hh := partialHostRow_overlapDistance_off hT (b.below _ hA) (⟨y,w,hw⟩ : CutPairs P A)
  change overlapDistance (partialHostRow P T A y) (partialHostRow P T A w) =
    overlapDistance ((P y).restrict A) ((P w).restrict A) at hh
  rw [he, hloc] at hh
  exact hh

theorem partialHostRow_meet_mass {b : BaseSigma X} (hF : PastingsClosed b P)
    (hs : ComplementaryCutSingular b P T) [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hm : CutMassReadout b P T) {A : Set X} (hA : MeasurableSet[b.sigma] A) (y z : Y) :
    (partialHostRow P T A y ⊓ partialHostRow P T A z) univ =
      ((P y).restrict A ⊓ (P z).restrict A) univ := by
  let u := partialHostRow P T A y
  let v := partialHostRow P T A z
  let r := (P y).restrict A
  let s := (P z).restrict A
  have hmass : u univ = r univ := (hm A hA y).trans (Measure.restrict_apply_univ A).symm
  have hdist := partialHostRow_overlapDistance hF hs hT hA y z
  change overlapDistance u v = overlapDistance r s at hdist
  unfold overlapDistance at hdist
  rw [hmass] at hdist
  have hEq : ((u ⊓ v) univ).toReal = ((r ⊓ s) univ).toReal := by linarith only [hdist]
  have : IsFiniteMeasure (u ⊓ v) := isFiniteMeasure_of_le u inf_le_left
  have : IsFiniteMeasure (r ⊓ s) := isFiniteMeasure_of_le r inf_le_left
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hEq

#print axioms partialHostRow_same_on
#print axioms partialHostRow_overlapDistance
#print axioms partialHostRow_meet_mass
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (T y)]

/-- A physical partial row over an admitted base cut and supported on
one original event. No spatial carrier on the host is part of this data. -/
structure SupportedPartialRow (b : BaseSigma X) (P : Y → Measure X) (C : Set X) where
  patch : Set X
  measurablePatch : MeasurableSet[b.sigma] patch
  row : Y
  supported : ((P row).restrict patch) Cᶜ = 0

noncomputable def eventBandGenerators (b : BaseSigma X) (P : Y → Measure X)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)] (C : Set X)
    (r : SupportedPartialRow b P C) : Measure Ω :=
  partialHostRow P T r.patch r.row

instance (b : BaseSigma X) (P : Y → Measure X) (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)]
    (C : Set X) (r : SupportedPartialRow b P C) : IsFiniteMeasure (eventBandGenerators b P T C r) :=
  inferInstanceAs (IsFiniteMeasure (partialHostRow P T r.patch r.row))

/-- The normalized partial row is available in the actual lift family.
The exact meet is the original fragment carried by the selected event. -/
def EventOverlapWitness (b : BaseSigma X) (P : Y → Measure X) : Prop :=
  ∀ (y : Y) (C : Set X), MeasurableSet C → ∃ r : SupportedPartialRow b P C,
    (P y).restrict r.patch ⊓ (P r.row).restrict r.patch = (P y).restrict C

theorem eventBandGenerators_singular_of_disjoint {b : BaseSigma X} (hF : PastingsClosed b P)
    (hs : ComplementaryCutSingular b P T) [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hm : CutMassReadout b P T) {C D : Set X} (hC : MeasurableSet C)
    (hCD : Disjoint C D) (r : SupportedPartialRow b P C) (s : SupportedPartialRow b P D) :
    eventBandGenerators b P T C r ⟂ₘ eventBandGenerators b P T D s := by
  let u := partialHostRow P T r.patch r.row
  let v := partialHostRow P T s.patch s.row
  let w := u ⊓ v
  have hu := finiteBandPart_mem (cutChanges P T r.patch) (T r.row)
  have hv := finiteBandPart_mem (cutChanges P T s.patch) (T s.row)
  have hlu : w ≤ partialHostRow P T (r.patch ∩ s.patch) r.row := calc
    _ ≤ finiteBandPart (cutChanges P T s.patch) u :=
      finiteBandPart_greatest _ (hv.mono inf_le_right) inf_le_left
    _ = partialHostRow P T (s.patch ∩ r.patch) r.row :=
      recoveredCut_intersection hF T hs s.measurablePatch r.measurablePatch (T r.row)
    _ = _ := congrArg (fun A => partialHostRow P T A r.row) (inter_comm s.patch r.patch)
  have hlv : w ≤ partialHostRow P T (r.patch ∩ s.patch) s.row := calc
    _ ≤ finiteBandPart (cutChanges P T r.patch) v :=
      finiteBandPart_greatest _ (hu.mono inf_le_left) inf_le_right
    _ = _ := recoveredCut_intersection hF T hs r.measurablePatch s.measurablePatch (T s.row)
  have hnull : ((P s.row).restrict s.patch) C = 0 :=
    measure_mono_null (fun x hx hxd => Set.disjoint_left.mp hCD hx hxd) s.supported
  have hr : ((P r.row).restrict r.patch) ⟂ₘ ((P s.row).restrict s.patch) :=
    ⟨Cᶜ, hC.compl, r.supported, by simpa only [compl_compl] using hnull⟩
  have hr' := hr.mono
    (Measure.restrict_mono_set (P r.row) (inter_subset_left : r.patch ∩ s.patch ⊆ r.patch))
    (Measure.restrict_mono_set (P s.row) (inter_subset_right : r.patch ∩ s.patch ⊆ s.patch))
  have h0 : ((P r.row).restrict (r.patch ∩ s.patch) ⊓
      (P s.row).restrict (r.patch ∩ s.patch)) univ = 0 := by
    have he : (P r.row).restrict (r.patch ∩ s.patch) ⊓
        (P s.row).restrict (r.patch ∩ s.patch) = 0 := hr'.disjoint.eq_bot
    simp [he]
  have h0' : (partialHostRow P T (r.patch ∩ s.patch) r.row ⊓
      partialHostRow P T (r.patch ∩ s.patch) s.row) univ = 0 :=
    (partialHostRow_meet_mass hF hs hT hm (r.measurablePatch.inter s.measurablePatch) _ _).trans h0
  have hw : w = 0 := Measure.measure_univ_eq_zero.mp
    (nonpos_iff_eq_zero.mp (((le_inf hlu hlv) univ).trans_eq h0'))
  exact Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr hw)

theorem eventBandProjection_mass_lower {b : BaseSigma X} (hF : PastingsClosed b P)
    (hs : ComplementaryCutSingular b P T) [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hm : CutMassReadout b P T) (hw : EventOverlapWitness b P)
    (y : Y) {C : Set X} (hC : MeasurableSet C) :
    (P y) C ≤ finiteBandPart (eventBandGenerators b P T C) (T y) univ := by
  obtain ⟨r, hr⟩ := hw y C hC
  let v := partialHostRow P T r.patch y ⊓ eventBandGenerators b P T C r
  have hv : v ≤ T y := inf_le_left.trans (finiteBandPart_le _ _)
  have hG := (CountablyGeneratedAC.generator (eventBandGenerators b P T C) r).mono
    (inf_le_right : v ≤ eventBandGenerators b P T C r)
  have he : v univ = (P y) C := by
    change (partialHostRow P T r.patch y ⊓ partialHostRow P T r.patch r.row) univ = _
    rw [partialHostRow_meet_mass hF hs hT hm r.measurablePatch, hr, Measure.restrict_apply_univ]
  exact he.symm.trans_le ((finiteBandPart_greatest _ hG hv) univ)

/-- The literal band-mass readout of an original event, now using the
normalized row witness instead of a given observation. -/
theorem eventBandProjection_mass {b : BaseSigma X} (hF : PastingsClosed b P)
    (hs : ComplementaryCutSingular b P T) [∀ a : Y, IsFiniteMeasure (P a)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hm : CutMassReadout b P T) (hMass : ∀ y, T y univ = P y univ)
    (hw : EventOverlapWitness b P) (y : Y) {C : Set X} (hC : MeasurableSet C) :
    finiteBandPart (eventBandGenerators b P T C) (T y) univ = (P y) C := by
  let L := finiteBandPart (eventBandGenerators b P T C) (T y)
  let R := finiteBandPart (eventBandGenerators b P T Cᶜ) (T y)
  have hL := eventBandProjection_mass_lower hF hs hT hm hw y hC
  have hR := eventBandProjection_mass_lower hF hs hT hm hw y hC.compl
  have hd : L ⟂ₘ R := finiteBandParts_singular _ _
    (eventBandGenerators_singular_of_disjoint hF hs hT hm hC disjoint_compl_right) _ _
  have hsubset : R ≤ finiteBandRest (eventBandGenerators b P T C) (T y) :=
    dominated_by_left_of_singular_right
      ((finiteBandPart_le _ _).trans_eq
        ((add_comm _ L).trans (finiteBandPart_add_rest (eventBandGenerators b P T C) (T y))).symm)
      hd.symm
  have hsum : L + R ≤ T y := calc
    _ ≤ L + finiteBandRest (eventBandGenerators b P T C) (T y) := add_le_add le_rfl hsubset
    _ = _ := finiteBandPart_add_rest _ _
  have hup : L univ + R univ ≤ (P y) C + (P y) Cᶜ := by
    simpa only [Measure.add_apply, hMass, measure_add_measure_compl hC] using hsum univ
  apply le_antisymm _ hL
  exact (ENNReal.add_le_add_iff_right (measure_ne_top (P y) Cᶜ)).mp
    ((add_le_add le_rfl hR).trans hup)

#print axioms eventBandGenerators_singular_of_disjoint
#print axioms eventBandProjection_mass
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X B Ω Y : Type*} [MeasurableSpace X] [mb : MeasurableSpace B] [MeasurableSpace Ω]

/-- The admitted source events are exactly inverse images of measurable
base events; no point selectors or standard-Borel conditions. -/
def measurablePullbackBase {p : X → B} (hp : Measurable p) : BaseSigma X where
  sigma := mb.comap p
  below := fun _ h => by
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp h
    exact hp hA

/-- Full fixed-marginal families in an AC-saturated source band satisfy
this condition. It asks only for the AC fill of each normalized row. -/
def ACCompleteLiftFamily (P : Y → Measure X) (p : X → B) (m : Measure B) : Prop :=
  ∀ (y : Y) (η : Measure X), η ≪ P y → η.map p = m → ∃ z : Y, P z = η

theorem measurablePullbackBase_common_marginal {P : Y → Measure X} {p : X → B}
    (hp : Measurable p) (m : Measure B) (hm : ∀ y, (P y).map p = m) :
    CommonBaseMarginal (measurablePullbackBase hp) P := by
  intro E hE y z
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  calc
    _ = ((P y).map p) A := (Measure.map_apply hp hA).symm
    _ = m A := congrArg (fun ν : Measure B => ν A) (hm y)
    _ = ((P z).map p) A := congrArg (fun ν : Measure B => ν A) (hm z).symm
    _ = _ := Measure.map_apply hp hA

/-- Actual normalized partial rows give the event-match witness, with
their complement filled by the original source law in the same band. -/
theorem eventOverlapWitness_of_ACCompleteLiftFamily (P : Y → Measure X)
    [∀ y, IsFiniteMeasure (P y)] {p : X → B} (hp : Measurable p) (m : Measure B)
    [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m) (hF : ACCompleteLiftFamily P p m) :
    EventOverlapWitness (measurablePullbackBase hp) P := by
  intro y C hC
  let v := (P y).restrict C
  let w := (P y).restrict Cᶜ
  let A := partialRowPatch v p m
  have hA : MeasurableSet A := partialRowPatch_measurable v p m
  have hρ : v + w = P y := Measure.restrict_add_restrict_compl hC
  have hle : v.map p ≤ m := (Measure.map_mono Measure.restrict_le_self hp).trans_eq (hm y)
  have hs : v ⟂ₘ w := by
    refine ⟨Cᶜ, hC.compl, ?_, ?_⟩
    · simp [v, Measure.restrict_apply' hC, compl_inter_self]
    · simp [w, Measure.restrict_apply' hC.compl, inter_compl_self]
  obtain ⟨hMap, hRes, hAC⟩ := normalizedPartialRow_fill hp hle Measure.restrict_le_self (hm y)
  obtain ⟨z, hz⟩ := hF y (filledPartialRow v (P y) p m) hAC hMap
  have hBase : MeasurableSet[(measurablePullbackBase hp).sigma] (p ⁻¹' A) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,rfl⟩
  have hre : (P z).restrict (p ⁻¹' A) = normalizedPartialRow v p m := by
    rw [hz]
    exact hRes
  have hsupport : (normalizedPartialRow v p m) Cᶜ = 0 :=
    (normalizedPartialRow_absolutelyContinuous v p m) (by
      simp [v, Measure.restrict_apply' hC, compl_inter_self])
  refine ⟨⟨p ⁻¹' A,hBase,z,?_⟩,?_⟩
  · rw [hre]
    exact hsupport
  · change (P y).restrict (p ⁻¹' A) ⊓ (P z).restrict (p ⁻¹' A) = v
    rw [hre]
    exact normalizedPartialRow_meet hp hle hρ hs

/-- Literal unmarked band-mass readout of every original measurable
event for a branching, fixed-marginal AC-complete family. -/
theorem originalEventBand_mass_of_branching_isometry (P : Y → Measure X)
    [∀ y, IsFiniteMeasure (P y)] {p : X → B} (hp : Measurable p) (m : Measure B)
    [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m) (hFill : ACCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hs : SingularRowsOnCuts (measurablePullbackBase hp) P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hMass : ∀ y, T y univ = P y univ)
    (y : Y) {C : Set X} (hC : MeasurableSet C) :
    finiteBandPart (eventBandGenerators (measurablePullbackBase hp) P T C) (T y) univ = (P y) C :=
  eventBandProjection_mass hF (complementaryCutSingular_of_isometry hF T hT) hT
    (cutMassReadout_of_branching_isometry hF T hT hMass
      (measurablePullbackBase_common_marginal hp m hm) hs)
    hMass (eventOverlapWitness_of_ACCompleteLiftFamily P hp m hm hFill) y hC

#print axioms eventOverlapWitness_of_ACCompleteLiftFamily
#print axioms originalEventBand_mass_of_branching_isometry
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X B Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]

/-- Normalization, exact meet, and an AC-complete filling of the
literal partial row in the printed reconstruction proof. -/
theorem normalized_partial_row_geometry (v w ρ : Measure X) {p : X → B} (hp : Measurable p)
    (m : Measure B) [IsFiniteMeasure v] [IsFiniteMeasure m]
    (h : v.map p ≤ m) (hρ : v + w = ρ) (hd : v ⟂ₘ w) (hm : ρ.map p = m) :
    let A := partialRowPatch v p m
    let r := normalizedPartialRow v p m
    let f := filledPartialRow v ρ p m
    r.map p = m.restrict A ∧
    r.withDensity (clippedBaseDensity v p m ∘ p) = v ∧
    r ≪ v ∧ ρ.restrict (p ⁻¹' A) ⊓ r = v ∧
    f.map p = m ∧ f.restrict (p ⁻¹' A) = r ∧ f ≪ ρ := by
  exact ⟨normalizedPartialRow_map hp h, normalizedPartialRow_recover hp h,
    normalizedPartialRow_absolutelyContinuous v p m, normalizedPartialRow_meet hp h hρ hd,
    normalizedPartialRow_fill hp h ((Measure.le_add_right le_rfl).trans_eq hρ) hm⟩

/-- The original event's output band family, defined intrinsically by
global recovered cut projections, never by choosing one host set. -/
noncomputable def eventBandReadoutFamily (b : BaseSigma X) (P : Y → Measure X)
    (T : Y → Measure Ω) (C : Set X) (r : SupportedPartialRow b P C) : Measure Ω :=
  recoveredBandProjection (cutChanges P T r.patch) (T r.row)

/-- The original event mass equals the mass of its image-band projection
under the literal partial-row construction. -/
theorem bandMass_original_event_of_isometry (P : Y → Measure X)
    [∀ y, IsFiniteMeasure (P y)] {p : X → B} (hp : Measurable p) (m : Measure B)
    [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m) (hFill : ACCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hs : SingularRowsOnCuts (measurablePullbackBase hp) P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hMass : ∀ y, T y univ = P y univ)
    (y : Y) {C : Set X} (hC : MeasurableSet C) :
    recoveredBandProjection (eventBandReadoutFamily (measurablePullbackBase hp) P T C) (T y) univ =
      (P y) C := by
  have he : eventBandReadoutFamily (measurablePullbackBase hp) P T C =
      eventBandGenerators (measurablePullbackBase hp) P T C := funext (fun r =>
    recoveredBandProjection_eq (cutChanges P T r.patch) (T r.row))
  rw [he, recoveredBandProjection_eq]
  exact originalEventBand_mass_of_branching_isometry P hp m hm hFill hF hs T hT hMass y hC

#print axioms normalized_partial_row_geometry
#print axioms bandMass_original_event_of_isometry
end InvariantsAndUniversality.MeasureGeometry


open MeasureTheory Set
open scoped ENNReal NNReal
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y K : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (T y)]
set_option maxHeartbeats 600000

theorem eventBandGenerators_mem_larger {C D : Set X} (h : C ⊆ D)
    (r : SupportedPartialRow b P C) :
    CountablyGeneratedAC (eventBandGenerators b P T D) (eventBandGenerators b P T C r) := by
  let s : SupportedPartialRow b P D :=
    ⟨r.patch, r.measurablePatch, r.row, measure_mono_null (compl_subset_compl.mpr h) r.supported⟩
  exact CountablyGeneratedAC.generator (eventBandGenerators b P T D) s

theorem eventBandGenerators_mem_image {C : Set X} (r : SupportedPartialRow b P C) :
    CountablyGeneratedAC T (eventBandGenerators b P T C r) :=
  (CountablyGeneratedAC.generator T r.row).mono (finiteBandPart_le _ _)

variable [∀ y, IsFiniteMeasure (P y)]
variable (hF : PastingsClosed b P) (hs : ComplementaryCutSingular b P T)
variable (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
variable (hm : CutMassReadout b P T) (hMass : ∀ y, T y univ = P y univ)
variable (hw : EventOverlapWitness b P)

include hF hs hT hm hMass hw in
theorem originalEventBands_disjoint_join [Countable K] {C : K → Set X} (hC : ∀ n, MeasurableSet (C n))
    (hd : Pairwise (Function.onFun Disjoint C)) (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (eventBandGenerators b P T (⋃ n, C n)) μ =
      Measure.sum (fun n => finiteBandPart (eventBandGenerators b P T (C n)) μ) := by
  let H := eventBandGenerators b P T (⋃ n, C n)
  let G (n : K) := eventBandGenerators b P T (C n)
  let A (k : Σ n, SupportedPartialRow b P (C n)) := G k.1 k.2
  have hGH : ∀ k, CountablyGeneratedAC H (A k) := fun k =>
    eventBandGenerators_mem_larger (subset_iUnion C k.1) k.2
  have hH : ∀ j, CountablyGeneratedAC T (H j) := eventBandGenerators_mem_image
  have hsing : ∀ ⦃i j : K⦄, i ≠ j → ∀ x y, G i x ⟂ₘ G j y := by
    intro i j hij x y
    exact eventBandGenerators_singular_of_disjoint hF hs hT hm (hC _) (hd hij) x y
  have hsum (ν : Measure Ω) [IsFiniteMeasure ν] :
      finiteBandPart A ν = Measure.sum (fun n => finiteBandPart (G n) ν) :=
    finiteBandPart_countable_disjoint_sum G hsing ν
  have htest (y : Y) : finiteBandPart A (T y) = finiteBandPart H (T y) := by
    let : IsFiniteMeasure (finiteBandPart A (T y)) :=
      isFiniteMeasure_of_le (T y) (finiteBandPart_le A (T y))
    apply Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_mono_family A H hGH (T y))
    rw [hsum (T y), Measure.sum_apply _ MeasurableSet.univ]
    have hcon (n : K) : finiteBandPart (G n) (T y) univ = P y (C n) :=
      eventBandProjection_mass hF hs hT hm hMass hw y (hC n)
    simp only [hcon]
    exact (measure_iUnion hd hC).symm.trans
      (eventBandProjection_mass hF hs hT hm hMass hw y (MeasurableSet.iUnion hC)).symm
  exact (finiteBandPart_global_eq_of_agree_on_generators A H T hGH hH htest μ).symm.trans (hsum μ)

include hm in
omit [∀ y, IsFiniteMeasure (P y)] in
theorem originalEventBands_empty (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (eventBandGenerators b P T (∅ : Set X)) μ = 0 := by
  apply finiteBandPart_eq_zero_of_singular
  intro r
  have h0 : eventBandGenerators b P T ∅ r univ = 0 := by
    change partialHostRow P T r.patch r.row univ = 0
    have he : ((P r.row).restrict r.patch) univ = 0 := by simpa using r.supported
    exact (hm r.patch r.measurablePatch r.row).trans (by simpa only [Measure.restrict_apply_univ] using he)
  rw [Measure.measure_univ_eq_zero.mp h0]
  exact Measure.MutuallySingular.zero_right

#print axioms originalEventBands_disjoint_join
#print axioms originalEventBands_empty

end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (T y)] [∀ y, IsFiniteMeasure (P y)]
variable (hF : PastingsClosed b P) (hs : ComplementaryCutSingular b P T)
variable (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
variable (hm : CutMassReadout b P T) (hMass : ∀ y, T y univ = P y univ)
variable (hw : EventOverlapWitness b P)
set_option maxHeartbeats 600000

include hF hs hT hm hMass hw in
/-- Positive decoder on all finite host test laws, with mass recovery on the image band. -/
noncomputable def sourceEventDecoder (μ : Measure Ω) [IsFiniteMeasure μ] : Measure X :=
  Measure.ofMeasurable (fun C _ => finiteBandPart (eventBandGenerators b P T C) μ univ)
    (by rw [originalEventBands_empty hm μ]; rfl)
    (by
      intro C hC hd
      rw [originalEventBands_disjoint_join hF hs hT hm hMass hw hC hd μ]
      exact Measure.sum_apply _ MeasurableSet.univ)

include hF hs hT hm hMass hw in
theorem sourceEventDecoder_apply (μ : Measure Ω) [IsFiniteMeasure μ] {C : Set X}
    (hC : MeasurableSet C) :
    sourceEventDecoder hF hs hT hm hMass hw μ C =
      finiteBandPart (eventBandGenerators b P T C) μ univ :=
  Measure.ofMeasurable_apply C hC

theorem sourceEventDecoder_add (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    sourceEventDecoder hF hs hT hm hMass hw (μ + ν) =
      sourceEventDecoder hF hs hT hm hMass hw μ + sourceEventDecoder hF hs hT hm hMass hw ν := by
  ext C hC
  simp only [sourceEventDecoder_apply hF hs hT hm hMass hw _ hC, Measure.add_apply,
    finiteBandPart_add]

theorem sourceEventDecoder_smul (c : ℝ≥0) (μ : Measure Ω) [IsFiniteMeasure μ] :
    sourceEventDecoder hF hs hT hm hMass hw (c • μ) =
      c • sourceEventDecoder hF hs hT hm hMass hw μ := by
  ext C hC
  simp only [sourceEventDecoder_apply hF hs hT hm hMass hw _ hC, Measure.smul_apply,
    finiteBandPart_smul_nnreal]

theorem sourceEventDecoder_recovers (y : Y) :
    sourceEventDecoder hF hs hT hm hMass hw (T y) = P y := by
  ext C hC
  exact (sourceEventDecoder_apply hF hs hT hm hMass hw _ hC).trans
    (eventBandProjection_mass hF hs hT hm hMass hw y hC)

include hF hs hT hm hMass hw in
theorem originalEventBand_univ_eq_image (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (eventBandGenerators b P T univ) μ = finiteBandPart T μ := by
  let H := eventBandGenerators b P T univ
  have hH : ∀ r, CountablyGeneratedAC T (H r) := eventBandGenerators_mem_image
  have hfix (y : Y) : finiteBandPart H (T y) = T y := by
    let : IsFiniteMeasure (finiteBandPart H (T y)) :=
      isFiniteMeasure_of_le (T y) (finiteBandPart_le H (T y))
    apply Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_le H (T y))
    exact (eventBandProjection_mass hF hs hT hm hMass hw y MeasurableSet.univ).trans (hMass y).symm
  apply finiteBandPart_global_eq_of_agree_on_generators H T T hH (CountablyGeneratedAC.generator T) _ μ
  intro y
  rw [hfix]
  exact (le_antisymm (finiteBandPart_le T _) (finiteBandPart_greatest _
    (CountablyGeneratedAC.generator T y) le_rfl)).symm

theorem sourceEventDecoder_mass (μ : Measure Ω) [IsFiniteMeasure μ] :
    sourceEventDecoder hF hs hT hm hMass hw μ univ = finiteBandPart T μ univ :=
  (sourceEventDecoder_apply hF hs hT hm hMass hw μ MeasurableSet.univ).trans
    (congrArg (fun σ : Measure Ω => σ univ) (originalEventBand_univ_eq_image hF hs hT hm hMass hw μ))

theorem sourceEventDecoder_band_mass (μ : Measure Ω) [IsFiniteMeasure μ]
    (hμ : CountablyGeneratedAC T μ) : sourceEventDecoder hF hs hT hm hMass hw μ univ = μ univ :=
  (sourceEventDecoder_mass hF hs hT hm hMass hw μ).trans
    (congrArg (fun σ : Measure Ω => σ univ)
      (le_antisymm (finiteBandPart_le T μ) (finiteBandPart_greatest T hμ le_rfl)))

theorem sourceEventDecoder_mem_source (μ : Measure Ω) [IsFiniteMeasure μ]
    (hμ : CountablyGeneratedAC T μ) :
    CountablyGeneratedAC P (sourceEventDecoder hF hs hT hm hMass hw μ) := by
  obtain ⟨J, hJ, hμJ⟩ := hμ
  let := hJ.to_subtype
  refine ⟨J,hJ,Measure.AbsolutelyContinuous.mk ?_⟩
  intro C hC hnull
  rw [sourceEventDecoder_apply hF hs hT hm hMass hw μ hC]
  let G := eventBandGenerators b P T C
  have hz (j : J) : finiteBandPart G (T j.1) = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [eventBandProjection_mass hF hs hT hm hMass hw _ hC]
    exact nonpos_iff_eq_zero.mp (((Measure.le_sum (fun i : J => P i.1) j) C).trans_eq hnull)
  have hsing (r : SupportedPartialRow b P C) : μ ⟂ₘ G r := by
    refine (Measure.MutuallySingular.sum_right.mpr ?_).mono_ac
      (Measure.AbsolutelyContinuous.refl _) hμJ |>.symm
    intro j
    have hj := finiteBandRest_singular G (T j.1) r
    have he := finiteBandPart_add_rest G (T j.1)
    rw [hz j, zero_add] at he
    rw [he] at hj
    exact hj.symm
  rw [finiteBandPart_eq_zero_of_singular G μ hsing]
  rfl

#print axioms sourceEventDecoder
#print axioms sourceEventDecoder_recovers
#print axioms sourceEventDecoder_mem_source

end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (T y)] [∀ y, IsFiniteMeasure (P y)]
variable (hF : PastingsClosed b P) (hs : ComplementaryCutSingular b P T)
variable (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
variable (hm : CutMassReadout b P T) (hMass : ∀ y, T y univ = P y univ)
variable (hw : EventOverlapWitness b P)
set_option maxHeartbeats 600000

instance finiteBandPart_isFiniteMeasure {I : Type*} (G : I → Measure Ω)
    [∀ i, IsFiniteMeasure (G i)] (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsFiniteMeasure (finiteBandPart G μ) := isFiniteMeasure_of_le μ (finiteBandPart_le G μ)

include hF hs hT hm hMass hw in
theorem originalEventBands_disjoint_union {C D : Set X} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hd : Disjoint C D) (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (eventBandGenerators b P T (C ∪ D)) μ =
      finiteBandPart (eventBandGenerators b P T C) μ + finiteBandPart (eventBandGenerators b P T D) μ := by
  let E (i : Fin 2) := if i = 0 then C else D
  have hE : ∀ i, MeasurableSet (E i) := fun i => by by_cases h : i = 0 <;> simp [E,h,hC,hD]
  have hdE : Pairwise (Function.onFun Disjoint E) := by
    show ∀ i j : Fin 2, i ≠ j → Disjoint (E i) (E j)
    simp only [Fin.forall_fin_two, E]
    simp [hd, hd.symm]
  have he : (⋃ i, E i) = C ∪ D := by
    ext x
    simp [E, Fin.exists_fin_two]
  calc
    _ = finiteBandPart (eventBandGenerators b P T (⋃ i, E i)) μ := by rw [he]
    _ = _ := by
      rw [originalEventBands_disjoint_join hF hs hT hm hMass hw hE hdE μ,
        Measure.sum_fintype, Fin.sum_univ_two]
      rfl

include hF hs hT hm hMass hw in
theorem originalEventBands_intersection {C D : Set X} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (eventBandGenerators b P T C) (finiteBandPart (eventBandGenerators b P T D) μ) =
      finiteBandPart (eventBandGenerators b P T (C ∩ D)) μ := by
  let A := eventBandGenerators b P T (D ∩ C)
  let B := eventBandGenerators b P T (D \ C)
  let G := eventBandGenerators b P T C
  have hd : Disjoint (D ∩ C) (D \ C) :=
    Set.disjoint_left.mpr (fun _ h1 h2 => h2.2 h1.2)
  have hde : finiteBandPart (eventBandGenerators b P T D) μ =
      finiteBandPart A μ + finiteBandPart B μ := by
    have he := originalEventBands_disjoint_union hF hs hT hm hMass hw
      (hD.inter hC) (hD.diff hC) hd μ
    rw [Set.inter_union_sdiff] at he
    exact he
  have hcomp : finiteBandPart G (finiteBandPart A μ) = finiteBandPart A μ := by
    apply le_antisymm (finiteBandPart_le G _)
    apply finiteBandPart_greatest G _ le_rfl
    exact (finiteBandPart_mem A μ).of_generators
      (eventBandGenerators_mem_larger (inter_subset_right : D ∩ C ⊆ C))
  have h0 : finiteBandPart G (finiteBandPart B μ) = 0 := by
    apply finiteBandPart_eq_zero_of_singular G _
    intro r
    exact (finiteBandPart_mem B μ).singular_of_each (fun s =>
      (eventBandGenerators_singular_of_disjoint hF hs hT hm hC disjoint_sdiff_right r s).symm)
  change finiteBandPart G (finiteBandPart (eventBandGenerators b P T D) μ) = _
  have hCongr (a b : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b] (e : a = b) :
      finiteBandPart G a = finiteBandPart G b := by subst b; rfl
  rw [hCongr _ _ hde, finiteBandPart_add, hcomp, h0, add_zero]
  exact congrArg (fun S => finiteBandPart (eventBandGenerators b P T S) μ) (inter_comm D C)

theorem sourceEventDecoder_restrict (μ : Measure Ω) [IsFiniteMeasure μ]
    {C : Set X} (hC : MeasurableSet C) :
    sourceEventDecoder hF hs hT hm hMass hw (finiteBandPart (eventBandGenerators b P T C) μ) =
      (sourceEventDecoder hF hs hT hm hMass hw μ).restrict C := by
  ext E hE
  rw [sourceEventDecoder_apply hF hs hT hm hMass hw _ hE, Measure.restrict_apply hE,
    sourceEventDecoder_apply hF hs hT hm hMass hw _ (hE.inter hC),
    originalEventBands_intersection hF hs hT hm hMass hw hE hC μ]

#print axioms originalEventBands_intersection
#print axioms sourceEventDecoder_restrict
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (T y)] [∀ y, IsFiniteMeasure (P y)]
variable (hF : PastingsClosed b P) (hs : ComplementaryCutSingular b P T)
variable (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
variable (hm : CutMassReadout b P T) (hMass : ∀ y, T y univ = P y univ)
variable (hw : EventOverlapWitness b P)
set_option maxHeartbeats 600000

include hF hs hT hm hMass hw in
theorem originalEventBand_eq_baseCut {A : Set X} (hA : MeasurableSet[b.sigma] A)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (eventBandGenerators b P T A) μ = finiteBandPart (cutChanges P T A) μ := by
  let G := cutChanges P T A
  let H := eventBandGenerators b P T A
  have hA' := b.below A hA
  have hGH (q : CutPairs P A) : CountablyGeneratedAC H (G q) := by
    let r : SupportedPartialRow b P A :=
      ⟨A,hA,q.l,by simp [Measure.restrict_apply hA'.compl]⟩
    exact (CountablyGeneratedAC.generator H r).mono
      (finiteBandPart_greatest G (CountablyGeneratedAC.generator G q) Measure.sub_le)
  have htest (y : Y) : finiteBandPart G (T y) = finiteBandPart H (T y) := by
    apply Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_mono_family G H hGH (T y))
    exact (hm A hA y).trans (eventBandProjection_mass hF hs hT hm hMass hw y hA').symm
  exact (finiteBandPart_global_eq_of_agree_on_generators G H T hGH
    eventBandGenerators_mem_image htest μ).symm

/-- The single-indicator section identity for any physical partial row.
Neither the choice of filling nor a common spatial host carrier enters the identity. -/
theorem sourceEventDecoder_partial_indicator {A : Set X} (hA : MeasurableSet[b.sigma] A) (y : Y)
    {C : Set X} (hC : MeasurableSet C) :
    sourceEventDecoder hF hs hT hm hMass hw
      (finiteBandPart (eventBandGenerators b P T C) (partialHostRow P T A y)) =
        ((P y).restrict A).restrict C := by
  rw [sourceEventDecoder_restrict hF hs hT hm hMass hw _ hC]
  have h : sourceEventDecoder hF hs hT hm hMass hw (partialHostRow P T A y) = (P y).restrict A := by
    have he := sourceEventDecoder_restrict hF hs hT hm hMass hw (T y) (b.below A hA)
    have hm' := originalEventBand_eq_baseCut hF hs hT hm hMass hw hA (T y)
    have congr (α β : Measure Ω) [IsFiniteMeasure α] [IsFiniteMeasure β] (eq : α = β) :
        sourceEventDecoder hF hs hT hm hMass hw α = sourceEventDecoder hF hs hT hm hMass hw β := by
      subst β
      rfl
    exact (congr _ _ hm').symm.trans (he.trans (congrArg
      (fun σ : Measure X => σ.restrict A) (sourceEventDecoder_recovers hF hs hT hm hMass hw y)))
  rw [h]

#print axioms originalEventBand_eq_baseCut
#print axioms sourceEventDecoder_partial_indicator
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X B Ω Y I : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]

instance recoveredBandProjection_isFiniteMeasure (G : I → Measure Ω) (μ : Measure Ω)
    [IsFiniteMeasure μ] : IsFiniteMeasure (recoveredBandProjection G μ) :=
  isFiniteMeasure_of_le μ (sSup_le (fun _ h => h.1))

/-- Positive-cone portion of the original-event decoder, with its
single-indicator section identity. All event projections are intrinsic. -/
structure OriginalEventDecoderSpec (b : BaseSigma X) (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (T y)] (D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X) : Prop where
  readout : ∀ (μ : Measure Ω) [IsFiniteMeasure μ] {C : Set X}, MeasurableSet C →
    D μ C = recoveredBandProjection (eventBandReadoutFamily b P T C) μ univ
  add : ∀ (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν], D (μ + ν) = D μ + D ν
  smul : ∀ (c : ℝ≥0) (μ : Measure Ω) [IsFiniteMeasure μ], D (c • μ) = c • D μ
  recover : ∀ y, D (T y) = P y
  imageMass : ∀ (μ : Measure Ω) [IsFiniteMeasure μ], CountablyGeneratedAC T μ → (D μ) univ = μ univ
  sourceBand : ∀ (μ : Measure Ω) [IsFiniteMeasure μ], CountablyGeneratedAC T μ → CountablyGeneratedAC P (D μ)
  restrict : ∀ (μ : Measure Ω) [IsFiniteMeasure μ] {C : Set X}, MeasurableSet C →
    D (recoveredBandProjection (eventBandReadoutFamily b P T C) μ) = (D μ).restrict C
  partialIndicator : ∀ {A : Set X}, MeasurableSet[b.sigma] A → ∀ (y : Y) {C : Set X}, MeasurableSet C →
    D (recoveredBandProjection (eventBandReadoutFamily b P T C)
      (recoveredBandProjection (cutChanges P T A) (T y))) = ((P y).restrict A).restrict C

/-- Literal decode paragraph of Chapter 11, and the indicator identity
at the beginning of its principal-band section construction. -/
theorem original_event_decoder_of_branching_isometry (P : Y → Measure X)
    [∀ y, IsFiniteMeasure (P y)] {p : X → B} (hp : Measurable p) (m : Measure B)
    [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m) (hFill : ACCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hs : SingularRowsOnCuts (measurablePullbackBase hp) P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hMass : ∀ y, T y univ = P y univ) :
    ∃ D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X,
      OriginalEventDecoderSpec (measurablePullbackBase hp) P T D := by
  let hc := complementaryCutSingular_of_isometry hF T hT
  let hRead := cutMassReadout_of_branching_isometry hF T hT hMass
      (measurablePullbackBase_common_marginal hp m hm) hs
  let hW := eventOverlapWitness_of_ACCompleteLiftFamily P hp m hm hFill
  let D (μ : Measure Ω) [IsFiniteMeasure μ] := sourceEventDecoder hF hc hT hRead hMass hW μ
  have hcan (C : Set X) :
      eventBandReadoutFamily (measurablePullbackBase hp) P T C =
        eventBandGenerators (measurablePullbackBase hp) P T C :=
    funext (fun r => recoveredBandProjection_eq (cutChanges P T r.patch) (T r.row))
  have hpj (C : Set X) (μ : Measure Ω) [IsFiniteMeasure μ] :
      recoveredBandProjection (eventBandReadoutFamily (measurablePullbackBase hp) P T C) μ =
        finiteBandPart (eventBandGenerators (measurablePullbackBase hp) P T C) μ := by
    rw [hcan C, recoveredBandProjection_eq]
  have hDcongr (α β : Measure Ω) [IsFiniteMeasure α] [IsFiniteMeasure β] (eq : α = β) :
      D α = D β := by subst β; rfl
  refine ⟨D,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro μ _ C hC
    exact (sourceEventDecoder_apply hF hc hT hRead hMass hW μ hC).trans
      (congrArg (fun σ : Measure Ω => σ univ) (hpj C μ)).symm
  · intro μ ν _ _
    exact sourceEventDecoder_add hF hc hT hRead hMass hW μ ν
  · intro c μ _
    exact sourceEventDecoder_smul hF hc hT hRead hMass hW c μ
  · exact sourceEventDecoder_recovers hF hc hT hRead hMass hW
  · intro μ _ hμ
    exact sourceEventDecoder_band_mass hF hc hT hRead hMass hW μ hμ
  · intro μ _ hμ
    exact sourceEventDecoder_mem_source hF hc hT hRead hMass hW μ hμ
  · intro μ _ C hC
    exact (hDcongr _ _ (hpj C μ)).trans (sourceEventDecoder_restrict hF hc hT hRead hMass hW μ hC)
  · intro A hA y C hC
    refine (hDcongr _ _ (hpj C _)).trans ?_
    let t := recoveredBandProjection (cutChanges P T A) (T y)
    let z := partialHostRow P T A y
    have hmeq : t = z := recoveredBandProjection_eq (cutChanges P T A) (T y)
    have hEqProj : finiteBandPart (eventBandGenerators (measurablePullbackBase hp) P T C) t =
        finiteBandPart (eventBandGenerators (measurablePullbackBase hp) P T C) z := by
      dsimp only [t]
      have hcon (α β : Measure Ω) [IsFiniteMeasure α] [IsFiniteMeasure β] (e : α = β) :
        finiteBandPart (eventBandGenerators (measurablePullbackBase hp) P T C) α =
          finiteBandPart (eventBandGenerators (measurablePullbackBase hp) P T C) β := by subst β; rfl
      exact hcon _ _ hmeq
    exact (hDcongr _ _ hEqProj).trans (sourceEventDecoder_partial_indicator hF hc hT hRead hMass hW hA y hC)

#print axioms original_event_decoder_of_branching_isometry
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set
open scoped ENNReal NNReal
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y I : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
set_option maxHeartbeats 600000

theorem CountablyGeneratedAC.trans_ac {G : I → Measure Ω} {μ ν : Measure Ω}
    (h : CountablyGeneratedAC G μ) (ha : ν ≪ μ) : CountablyGeneratedAC G ν := by
  obtain ⟨J, hJ, hμ⟩ := h
  exact ⟨J,hJ,ha.trans hμ⟩

theorem finiteBandPart_eq_restrict_of_ac (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hν : ν ≪ μ) :
    finiteBandPart G ν = ν.restrict (bandCarrier G μ) := by
  let H := bandCarrier G μ
  apply finiteBandPart_eq_of_split G (Measure.restrict_add_restrict_compl (bandCarrier_measurable G μ))
  · exact (finiteBandPart_mem G μ).trans_ac (hν.restrict H)
  · intro i
    exact (finiteBandRest_singular G μ i).mono_ac (hν.restrict Hᶜ) (Measure.AbsolutelyContinuous.refl _)

variable {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (T y)]
variable {D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X}

/-- A spatial representative only on the principal cone of this θ. -/
noncomputable def principalEventCarrier (b : BaseSigma X) (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (T y)] (θ : Measure Ω) [IsFiniteMeasure θ] (C : Set X) : Set Ω :=
  bandCarrier (eventBandGenerators b P T C) θ

theorem principalEventCarrier_measurable (θ : Measure Ω) [IsFiniteMeasure θ] (C : Set X) :
    MeasurableSet (principalEventCarrier b P T θ C) :=
  bandCarrier_measurable _ θ

theorem principalEventCarrier_projection {θ ν : Measure Ω} [IsFiniteMeasure θ] [IsFiniteMeasure ν]
    (hν : ν ≪ θ) (C : Set X) :
    recoveredBandProjection (eventBandReadoutFamily b P T C) ν =
      ν.restrict (principalEventCarrier b P T θ C) := by
  have he : eventBandReadoutFamily b P T C = eventBandGenerators b P T C :=
    funext (fun r => recoveredBandProjection_eq (cutChanges P T r.patch) (T r.row))
  rw [he, recoveredBandProjection_eq, finiteBandPart_eq_restrict_of_ac _ hν]
  rfl

theorem originalDecoder_apply_principal (hD : OriginalEventDecoderSpec b P T D)
    {θ ν : Measure Ω} [IsFiniteMeasure θ] [IsFiniteMeasure ν] (hν : ν ≪ θ)
    {C : Set X} (hC : MeasurableSet C) :
    D ν C = ν (principalEventCarrier b P T θ C) := by
  rw [hD.readout ν hC, principalEventCarrier_projection hν, Measure.restrict_apply_univ]

theorem originalDecoder_on_restriction_disjoint_union (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hd : Pairwise (Function.onFun Disjoint E)) :
    D (θ.restrict (⋃ n, E n)) = Measure.sum (fun n => D (θ.restrict (E n))) := by
  ext C hC
  let H := principalEventCarrier b P T θ C
  have hH : MeasurableSet H := principalEventCarrier_measurable θ C
  have hleft : D (θ.restrict (⋃ n, E n)) C = (θ.restrict (⋃ n, E n)) H :=
    originalDecoder_apply_principal hD
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) hC
  have hright (n : ℕ) : D (θ.restrict (E n)) C = (θ.restrict (E n)) H :=
    originalDecoder_apply_principal hD
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) hC
  rw [hleft, Measure.restrict_iUnion hd hE, Measure.sum_apply _ hH, Measure.sum_apply _ hC]
  exact tsum_congr (fun n => (hright n).symm)

theorem originalDecoder_zero (hD : OriginalEventDecoderSpec b P T D) : D (0 : Measure Ω) = 0 := by
  ext C hC
  rw [originalDecoder_apply_principal hD (Measure.AbsolutelyContinuous.refl _) hC]
  rfl

theorem originalDecoder_isFiniteMeasure (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] : IsFiniteMeasure (D θ) := by
  refine ⟨?_⟩
  rw [originalDecoder_apply_principal hD (Measure.AbsolutelyContinuous.refl _) MeasurableSet.univ]
  exact measure_lt_top _ _

theorem finiteDecoder_congr (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : μ = ν) : D μ = D ν := by subst ν; rfl

/-- Density section by a transposed integral, rather than simultaneous
choice of carriers on the whole image band. -/
noncomputable def principalDensitySection (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] (f : X → ℝ≥0∞) : Measure Ω :=
  Measure.ofMeasurable (fun H _ => ∫⁻ x, f x ∂(D (θ.restrict H)))
    (by rw [finiteDecoder_congr (D := D) _ _ (Measure.restrict_empty (μ := θ)), originalDecoder_zero hD, lintegral_zero_measure])
    (by
      intro E hE hd
      rw [originalDecoder_on_restriction_disjoint_union hD θ hE hd, lintegral_sum_measure])

theorem principalDensitySection_apply (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] (f : X → ℝ≥0∞) {H : Set Ω} (hH : MeasurableSet H) :
    principalDensitySection hD θ f H = ∫⁻ x, f x ∂(D (θ.restrict H)) :=
  Measure.ofMeasurable_apply _ hH

theorem principalDensitySection_absoluteContinuous (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] (f : X → ℝ≥0∞) : principalDensitySection hD θ f ≪ θ := by
  apply Measure.AbsolutelyContinuous.mk
  intro H hH h0
  rw [principalDensitySection_apply hD θ f hH,
    finiteDecoder_congr (D := D) _ _ (Measure.restrict_eq_zero.mpr h0),
    originalDecoder_zero hD, lintegral_zero_measure]

theorem principalDensitySection_mass (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] (f : X → ℝ≥0∞) :
    principalDensitySection hD θ f univ = (D θ).withDensity f univ := by
  rw [principalDensitySection_apply hD θ f MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    finiteDecoder_congr (D := D) _ _ (Measure.restrict_univ (μ := θ)), Measure.restrict_univ]

theorem principalDensitySection_finite (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] (f : X → ℝ≥0∞) [IsFiniteMeasure ((D θ).withDensity f)] :
    IsFiniteMeasure (principalDensitySection hD θ f) :=
  ⟨(principalDensitySection_mass hD θ f).trans_lt (measure_lt_top _ _)⟩

theorem principalDensitySection_recovers (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] (f : X → ℝ≥0∞) [IsFiniteMeasure ((D θ).withDensity f)] :
    letI := principalDensitySection_finite hD θ f
    D (principalDensitySection hD θ f) = (D θ).withDensity f := by
  let := principalDensitySection_finite hD θ f
  ext C hC
  rw [originalDecoder_apply_principal hD (principalDensitySection_absoluteContinuous hD θ f) hC,
    principalDensitySection_apply hD θ f (principalEventCarrier_measurable θ C), withDensity_apply _ hC]
  rw [finiteDecoder_congr (D := D) _ _ (principalEventCarrier_projection (b := b) (P := P) (T := T) (Measure.AbsolutelyContinuous.refl θ) C).symm,
    hD.restrict θ hC]

#print axioms principalDensitySection_recovers
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (T y)]
variable {D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X}
set_option maxHeartbeats 600000

theorem originalDecoder_mono (hD : OriginalEventDecoderSpec b P T D)
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) : D μ ≤ D ν := by
  apply Measure.le_iff.mpr
  intro C hC
  rw [originalDecoder_apply_principal hD h.absolutelyContinuous hC,
    originalDecoder_apply_principal hD (Measure.AbsolutelyContinuous.refl ν) hC]
  exact h _

theorem principalDensitySection_congr_ae (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] {f g : X → ℝ≥0∞} (h : f =ᵐ[D θ] g) :
    principalDensitySection hD θ f = principalDensitySection hD θ g := by
  ext H hH
  rw [principalDensitySection_apply hD θ f hH, principalDensitySection_apply hD θ g hH]
  exact lintegral_congr_ae
    ((originalDecoder_mono hD (Measure.restrict_le_self (s := H))).absolutelyContinuous.ae_eq h)

theorem principalDensitySection_add (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] {f g : X → ℝ≥0∞} (hf : Measurable f) :
    principalDensitySection hD θ (f + g) =
      principalDensitySection hD θ f + principalDensitySection hD θ g := by
  ext H hH
  simp only [Measure.add_apply, principalDensitySection_apply hD θ _ hH, Pi.add_apply]
  exact lintegral_add_left hf g

theorem principalDensitySection_smul (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] (c : ℝ≥0) (f : X → ℝ≥0∞) :
    principalDensitySection hD θ (c • f) = c • principalDensitySection hD θ f := by
  ext H hH
  simp only [Measure.smul_apply, principalDensitySection_apply hD θ _ hH,
    Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact lintegral_const_mul' c f ENNReal.coe_ne_top

/-- The actual section on the principal source cone of the decoded row.
Its value outside that cone is not part of the specification. -/
noncomputable def principalRNSection (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] (ν : Measure X) : Measure Ω :=
  principalDensitySection hD θ (ν.rnDeriv (D θ))

theorem principalRNSection_AC (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] (ν : Measure X) : principalRNSection hD θ ν ≪ θ :=
  principalDensitySection_absoluteContinuous hD θ _

theorem principalRNSection_finite (hD : OriginalEventDecoderSpec b P T D)
    {θ : Measure Ω} [IsFiniteMeasure θ] {ν : Measure X} [IsFiniteMeasure ν] (hν : ν ≪ D θ) :
    IsFiniteMeasure (principalRNSection hD θ ν) := by
  let := originalDecoder_isFiniteMeasure hD θ
  have hw : IsFiniteMeasure ((D θ).withDensity (ν.rnDeriv (D θ))) := by
    rw [Measure.withDensity_rnDeriv_eq _ _ hν]
    infer_instance
  exact principalDensitySection_finite hD θ _

theorem principalRNSection_mass (hD : OriginalEventDecoderSpec b P T D)
    {θ : Measure Ω} [IsFiniteMeasure θ] {ν : Measure X} [IsFiniteMeasure ν] (hν : ν ≪ D θ) :
    principalRNSection hD θ ν univ = ν univ := by
  let := originalDecoder_isFiniteMeasure hD θ
  exact (principalDensitySection_mass hD θ _).trans
    (congrArg (fun μ : Measure X => μ univ) (Measure.withDensity_rnDeriv_eq _ _ hν))

theorem principalRNSection_recovers (hD : OriginalEventDecoderSpec b P T D)
    {θ : Measure Ω} [IsFiniteMeasure θ] {ν : Measure X} [IsFiniteMeasure ν] (hν : ν ≪ D θ) :
    letI := principalRNSection_finite hD hν
    D (principalRNSection hD θ ν) = ν := by
  let := originalDecoder_isFiniteMeasure hD θ
  have hw : IsFiniteMeasure ((D θ).withDensity (ν.rnDeriv (D θ))) := by
    rw [Measure.withDensity_rnDeriv_eq _ _ hν]
    infer_instance
  exact (principalDensitySection_recovers hD θ _).trans (Measure.withDensity_rnDeriv_eq _ _ hν)

theorem principalRNSection_add (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    principalRNSection hD θ (μ + ν) = principalRNSection hD θ μ + principalRNSection hD θ ν := by
  let := originalDecoder_isFiniteMeasure hD θ
  exact (principalDensitySection_congr_ae hD θ (Measure.rnDeriv_add μ ν (D θ))).trans
    (principalDensitySection_add hD θ (μ.measurable_rnDeriv (D θ)))

theorem principalRNSection_smul (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] (c : ℝ≥0) (μ : Measure X) [IsFiniteMeasure μ] :
    principalRNSection hD θ (c • μ) = c • principalRNSection hD θ μ := by
  let := originalDecoder_isFiniteMeasure hD θ
  exact (principalDensitySection_congr_ae hD θ (Measure.rnDeriv_smul_left μ (D θ) c)).trans
    (principalDensitySection_smul hD θ c _)

theorem principalRNSection_mono (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≤ ν) : principalRNSection hD θ μ ≤ principalRNSection hD θ ν := by
  have h' := principalRNSection_add hD θ (ν - μ) μ
  rw [Measure.sub_add_cancel_of_le h] at h'
  exact (Measure.le_add_left le_rfl).trans_eq h'.symm

theorem principalRNSection_inf (hD : OriginalEventDecoderSpec b P T D)
    {θ : Measure Ω} [IsFiniteMeasure θ] (hθ : CountablyGeneratedAC T θ)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≪ D θ) (hν : ν ≪ D θ) :
    principalRNSection hD θ (μ ⊓ ν) =
      principalRNSection hD θ μ ⊓ principalRNSection hD θ ν := by
  let J := principalRNSection hD θ
  let : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hμν : μ ⊓ ν ≪ D θ := (Measure.absolutelyContinuous_of_le inf_le_left).trans hμ
  let : IsFiniteMeasure (J (μ ⊓ ν)) := principalRNSection_finite hD hμν
  let : IsFiniteMeasure (J μ) := principalRNSection_finite hD hμ
  let : IsFiniteMeasure (J ν) := principalRNSection_finite hD hν
  let ξ := J μ ⊓ J ν
  let : IsFiniteMeasure ξ := isFiniteMeasure_of_le (J μ) inf_le_left
  have hξ : ξ ≪ θ := (Measure.absolutelyContinuous_of_le inf_le_left).trans (principalRNSection_AC hD θ μ)
  have hdμ : D ξ ≤ μ := (originalDecoder_mono hD (inf_le_left : ξ ≤ J μ)).trans_eq
    (principalRNSection_recovers hD hμ)
  have hdν : D ξ ≤ ν := (originalDecoder_mono hD (inf_le_right : ξ ≤ J ν)).trans_eq
    (principalRNSection_recovers hD hν)
  have hl : J (μ ⊓ ν) ≤ ξ := le_inf (principalRNSection_mono hD θ inf_le_left)
    (principalRNSection_mono hD θ inf_le_right)
  apply Measure.eq_of_le_of_measure_univ_eq hl
  rw [principalRNSection_mass hD hμν, ← hD.imageMass ξ (hθ.trans_ac hξ)]
  exact le_antisymm
    ((le_trans (by rw [principalRNSection_recovers hD hμν]) (originalDecoder_mono hD hl)) univ)
    ((le_inf hdμ hdν) univ)

#print axioms principalRNSection_recovers
#print axioms principalRNSection_inf
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y I : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (T y)]
variable {D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X}
set_option maxHeartbeats 600000

theorem principalRNSection_indicator (hD : OriginalEventDecoderSpec b P T D)
    (θ : Measure Ω) [IsFiniteMeasure θ] {C : Set X} (hC : MeasurableSet C) :
    principalRNSection hD θ ((D θ).restrict C) =
      recoveredBandProjection (eventBandReadoutFamily b P T C) θ := by
  let := originalDecoder_isFiniteMeasure hD θ
  have hf : Measurable (C.indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator hC
  have hrn := Measure.rnDeriv_withDensity (D θ) hf
  rw [withDensity_indicator_one hC] at hrn
  calc
    _ = principalDensitySection hD θ (C.indicator (1 : X → ℝ≥0∞)) :=
      principalDensitySection_congr_ae hD θ hrn
    _ = _ := by
      ext H hH
      rw [principalDensitySection_apply hD θ _ hH, lintegral_indicator_one hC,
        originalDecoder_apply_principal hD
          (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := H) : θ.restrict H ≤ θ)) hC,
        principalEventCarrier_projection (Measure.AbsolutelyContinuous.refl θ) C,
        Measure.restrict_apply (principalEventCarrier_measurable θ C), Measure.restrict_apply hH]
      rw [inter_comm]

theorem originalDecoder_sum (hD : OriginalEventDecoderSpec b P T D)
    (μ : I → Measure Ω) [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure (Measure.sum μ)] :
    D (Measure.sum μ) = Measure.sum (fun i => D (μ i)) := by
  ext C hC
  let ξ := Measure.sum μ
  let H := principalEventCarrier b P T ξ C
  have hH : MeasurableSet H := principalEventCarrier_measurable ξ C
  have hleft : D ξ C = ξ H := originalDecoder_apply_principal hD
    (Measure.AbsolutelyContinuous.refl ξ) hC
  have hright (i : I) : D (μ i) C = μ i H :=
    originalDecoder_apply_principal hD (Measure.le_sum μ i).absolutelyContinuous hC
  change D ξ C = _
  rw [hleft, Measure.sum_apply _ hC]
  exact (Measure.sum_apply μ hH).trans (tsum_congr (fun _ => (hright _).symm))

noncomputable def principalRowPiece (r : I → Measure X) [∀ i, IsFiniteMeasure (r i)]
    (ν : Measure X) [IsFiniteMeasure ν] (i : I) : Measure X :=
  finiteBandPart (fun _ : Unit => r i) ν

instance principalRowPiece_isFinite (r : I → Measure X) [∀ i, IsFiniteMeasure (r i)]
    (ν : Measure X) [IsFiniteMeasure ν] (i : I) : IsFiniteMeasure (principalRowPiece r ν i) :=
  inferInstanceAs (IsFiniteMeasure (finiteBandPart (fun _ : Unit => r i) ν))

theorem principalRowPiece_AC (r : I → Measure X) [∀ i, IsFiniteMeasure (r i)]
    (ν : Measure X) [IsFiniteMeasure ν] (i : I) : principalRowPiece r ν i ≪ r i := by
  have hG := finiteBandPart_mem (fun _ : Unit => r i) ν
  obtain ⟨J, _, hJ⟩ := hG
  exact hJ.trans (Measure.absolutelyContinuous_sum_left (fun _ => Measure.AbsolutelyContinuous.refl _))

theorem principalRowPieces_sum (r : I → Measure X) [∀ i, IsFiniteMeasure (r i)]
    (hr : Pairwise (Function.onFun Measure.MutuallySingular r))
    (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC r ν) :
    Measure.sum (principalRowPiece r ν) = ν := by
  obtain ⟨J,hJ,hac⟩ := hν
  let := hJ.to_subtype
  let G (j : J) (_ : Unit) := r j.1
  let A (j : Σ _ : J, Unit) := G j.1 j.2
  have hG : ∀ ⦃i j : J⦄, i ≠ j → ∀ x y, G i x ⟂ₘ G j y := by
    intro i j hij x y
    exact hr (fun e => hij (Subtype.ext e))
  have hmA : CountablyGeneratedAC A ν :=
    (CountablyGeneratedAC.sum (fun j : J =>
      CountablyGeneratedAC.generator A ⟨j, ()⟩)).trans_ac hac
  have he := finiteBandPart_countable_disjoint_sum G hG ν
  have h1 : finiteBandPart A ν = ν :=
    le_antisymm (finiteBandPart_le A ν) (finiteBandPart_greatest A hmA le_rfl)
  rw [h1] at he
  have hz (i : I) (hi : i ∉ J) : principalRowPiece r ν i = 0 := by
    apply finiteBandPart_eq_zero_of_singular
    intro _
    refine ((Measure.MutuallySingular.sum_right.mpr ?_).mono_ac
      (Measure.AbsolutelyContinuous.refl (r i)) hac).symm
    intro j
    exact hr (fun e => hi (e ▸ j.2))
  ext C hC
  have hs : Function.support (fun i => principalRowPiece r ν i C) ⊆ J := by
    intro i hi
    by_contra hni
    apply hi
    change principalRowPiece r ν i C = 0
    rw [hz i hni]
    rfl
  rw [Measure.sum_apply _ hC, ← tsum_subtype_eq_of_support_subset hs, ← Measure.sum_apply _ hC]
  exact congrArg (fun σ : Measure X => σ C) he.symm

#print axioms principalRNSection_indicator
#print axioms principalRowPieces_sum
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y I K : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (T y)]
variable {D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X}
set_option maxHeartbeats 600000

theorem CountablyGeneratedAC.sum_of_finite {G : K → Measure Ω} {μ : I → Measure Ω}
    [IsFiniteMeasure (Measure.sum μ)] (hm : ∀ i, CountablyGeneratedAC G (μ i)) :
    CountablyGeneratedAC G (Measure.sum μ) := by
  let J := Function.support (fun i => μ i univ)
  have hJ : J.Countable := Summable.countable_support_ennreal (by
    rw [← Measure.sum_apply μ MeasurableSet.univ]
    exact measure_ne_top _ _)
  let := hJ.to_subtype
  have he : Measure.sum μ = Measure.sum (fun j : J => μ j.1) := by
    ext C hC
    rw [Measure.sum_apply _ hC, Measure.sum_apply _ hC]
    symm
    apply tsum_subtype_eq_of_support_subset (f := fun i : I => μ i C) (s := J)
    intro i hi
    by_contra hni
    have hz : μ i = 0 := Measure.measure_univ_eq_zero.mp (not_not.mp hni)
    apply hi
    change μ i C = 0
    rw [hz]
    rfl
  rw [he]
  exact CountablyGeneratedAC.sum (fun j : J => hm j.1)

noncomputable def decodedPrincipalRows (_hD : OriginalEventDecoderSpec b P T D)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)] (i : I) : Measure X :=
  D (θ i)

instance decodedPrincipalRows_isFinite (hD : OriginalEventDecoderSpec b P T D)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)] (i : I) :
    IsFiniteMeasure (decodedPrincipalRows hD θ i) := originalDecoder_isFiniteMeasure hD (θ i)

/-- Assemble the local sections along disjoint decoded principal rows.
The actual output is countably supported in the family for each input;
no countability or common carrier is required of the full family. -/
noncomputable def disjointRNSection (hD : OriginalEventDecoderSpec b P T D)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)] (ν : Measure X) [IsFiniteMeasure ν] : Measure Ω :=
  Measure.sum (fun i => principalRNSection hD (θ i) (principalRowPiece (decodedPrincipalRows hD θ) ν i))

theorem disjointRNSection_mass (hD : OriginalEventDecoderSpec b P T D)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)]
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular (decodedPrincipalRows hD θ)))
    (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (decodedPrincipalRows hD θ) ν) :
    disjointRNSection hD θ ν univ = ν univ := by
  rw [disjointRNSection, Measure.sum_apply _ MeasurableSet.univ]
  have he := congrArg (fun σ : Measure X => σ univ) (principalRowPieces_sum _ hdis ν hν)
  rw [Measure.sum_apply _ MeasurableSet.univ] at he
  refine (tsum_congr (fun i => principalRNSection_mass hD ?_)).trans he
  exact principalRowPiece_AC (decodedPrincipalRows hD θ) ν i

theorem disjointRNSection_finite (hD : OriginalEventDecoderSpec b P T D)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)]
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular (decodedPrincipalRows hD θ)))
    (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (decodedPrincipalRows hD θ) ν) :
    IsFiniteMeasure (disjointRNSection hD θ ν) :=
  ⟨(disjointRNSection_mass hD θ hdis ν hν).trans_lt (measure_lt_top _ _)⟩

theorem disjointRNSection_mem_image (hD : OriginalEventDecoderSpec b P T D)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)] (hθ : ∀ i, CountablyGeneratedAC T (θ i))
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular (decodedPrincipalRows hD θ)))
    (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (decodedPrincipalRows hD θ) ν) :
    CountablyGeneratedAC T (disjointRNSection hD θ ν) := by
  let : IsFiniteMeasure (Measure.sum (fun i => principalRNSection hD (θ i)
      (principalRowPiece (decodedPrincipalRows hD θ) ν i))) := disjointRNSection_finite hD θ hdis ν hν
  apply CountablyGeneratedAC.sum_of_finite
  intro i
  exact (hθ i).trans_ac (principalRNSection_AC hD (θ i) _)

theorem disjointRNSection_recovers (hD : OriginalEventDecoderSpec b P T D)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)]
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular (decodedPrincipalRows hD θ)))
    (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (decodedPrincipalRows hD θ) ν) :
    letI := disjointRNSection_finite hD θ hdis ν hν
    D (disjointRNSection hD θ ν) = ν := by
  let := disjointRNSection_finite hD θ hdis ν hν
  let r := decodedPrincipalRows hD θ
  let μ (i : I) := principalRNSection hD (θ i) (principalRowPiece r ν i)
  let : ∀ i, IsFiniteMeasure (μ i) := fun i =>
    principalRNSection_finite hD (principalRowPiece_AC r ν i)
  let : IsFiniteMeasure (Measure.sum μ) := disjointRNSection_finite hD θ hdis ν hν
  change D (Measure.sum μ) = ν
  calc
    _ = Measure.sum (fun i => D (μ i)) := originalDecoder_sum hD μ
    _ = Measure.sum (principalRowPiece r ν) := congrArg Measure.sum
      (funext (fun i => principalRNSection_recovers hD (principalRowPiece_AC r ν i)))
    _ = _ := principalRowPieces_sum r hdis ν hν

#print axioms disjointRNSection_recovers
#print axioms disjointRNSection_mem_image
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y I : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (T y)]
variable {D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X}
set_option maxHeartbeats 600000

theorem disjointRNSection_add (hD : OriginalEventDecoderSpec b P T D)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    disjointRNSection hD θ (μ + ν) = disjointRNSection hD θ μ + disjointRNSection hD θ ν := by
  let r := decodedPrincipalRows hD θ
  have he (i : I) : principalRowPiece r (μ + ν) i = principalRowPiece r μ i + principalRowPiece r ν i :=
    finiteBandPart_add _ _ _
  ext C hC
  simp only [disjointRNSection, Measure.add_apply, Measure.sum_apply _ hC]
  have hpoint (i : I) :
      principalRNSection hD (θ i) (principalRowPiece r (μ + ν) i) C =
        principalRNSection hD (θ i) (principalRowPiece r μ i) C +
          principalRNSection hD (θ i) (principalRowPiece r ν i) C := by
    rw [he i, principalRNSection_add, Measure.add_apply]
  exact (tsum_congr hpoint).trans ENNReal.tsum_add

theorem disjointRNSection_smul (hD : OriginalEventDecoderSpec b P T D)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)] (c : ℝ≥0)
    (μ : Measure X) [IsFiniteMeasure μ] :
    disjointRNSection hD θ (c • μ) = c • disjointRNSection hD θ μ := by
  let r := decodedPrincipalRows hD θ
  have he (i : I) : principalRowPiece r (c • μ) i = c • principalRowPiece r μ i :=
    finiteBandPart_smul_nnreal _ _ _
  ext C hC
  simp only [disjointRNSection, Measure.smul_apply, Measure.sum_apply _ hC, ENNReal.smul_def, smul_eq_mul]
  have hpoint (i : I) : principalRNSection hD (θ i) (principalRowPiece r (c • μ) i) C =
      ↑c * principalRNSection hD (θ i) (principalRowPiece r μ i) C := by
    rw [he i, principalRNSection_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact (tsum_congr hpoint).trans ENNReal.tsum_mul_left

theorem disjointRNSection_mono (hD : OriginalEventDecoderSpec b P T D)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hle : μ ≤ ν) :
    disjointRNSection hD θ μ ≤ disjointRNSection hD θ ν := by
  have he := disjointRNSection_add hD θ (ν - μ) μ
  have hc (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : μ = ν) :
      disjointRNSection hD θ μ = disjointRNSection hD θ ν := by subst ν; rfl
  exact ((Measure.le_add_left le_rfl).trans_eq he.symm).trans_eq
    (hc _ _ (Measure.sub_add_cancel_of_le hle))

theorem disjointRNSection_inf (hD : OriginalEventDecoderSpec b P T D)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)] (hθ : ∀ i, CountablyGeneratedAC T (θ i))
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular (decodedPrincipalRows hD θ)))
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : CountablyGeneratedAC (decodedPrincipalRows hD θ) μ)
    (hν : CountablyGeneratedAC (decodedPrincipalRows hD θ) ν) :
    letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
    disjointRNSection hD θ (μ ⊓ ν) = disjointRNSection hD θ μ ⊓ disjointRNSection hD θ ν := by
  let J (ξ : Measure X) [IsFiniteMeasure ξ] := disjointRNSection hD θ ξ
  let : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hμν : CountablyGeneratedAC (decodedPrincipalRows hD θ) (μ ⊓ ν) := hμ.mono inf_le_left
  let : IsFiniteMeasure (J (μ ⊓ ν)) := disjointRNSection_finite hD θ hdis _ hμν
  let : IsFiniteMeasure (J μ) := disjointRNSection_finite hD θ hdis _ hμ
  let : IsFiniteMeasure (J ν) := disjointRNSection_finite hD θ hdis _ hν
  let ξ := J μ ⊓ J ν
  let : IsFiniteMeasure ξ := isFiniteMeasure_of_le (J μ) inf_le_left
  have hξ : CountablyGeneratedAC T ξ := (disjointRNSection_mem_image hD θ hθ hdis _ hμ).mono inf_le_left
  have hdμ : D ξ ≤ μ := (originalDecoder_mono hD (inf_le_left : ξ ≤ J μ)).trans_eq
    (disjointRNSection_recovers hD θ hdis _ hμ)
  have hdν : D ξ ≤ ν := (originalDecoder_mono hD (inf_le_right : ξ ≤ J ν)).trans_eq
    (disjointRNSection_recovers hD θ hdis _ hν)
  have hl : J (μ ⊓ ν) ≤ ξ := le_inf (disjointRNSection_mono hD θ inf_le_left)
    (disjointRNSection_mono hD θ inf_le_right)
  apply Measure.eq_of_le_of_measure_univ_eq hl
  rw [disjointRNSection_mass hD θ hdis _ hμν, ← hD.imageMass ξ hξ]
  exact le_antisymm
    ((le_trans (by rw [disjointRNSection_recovers hD θ hdis _ hμν]) (originalDecoder_mono hD hl)) univ)
    ((le_inf hdμ hdν) univ)

#print axioms disjointRNSection_inf
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y I B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

noncomputable def sourcePartial (b : BaseSigma X) (P : Y → Measure X)
    (r : SupportedPartialRow b P univ) : Measure X := (P r.row).restrict r.patch

instance sourcePartial_isFinite (b : BaseSigma X) (P : Y → Measure X) [∀ y, IsFiniteMeasure (P y)]
    (r : SupportedPartialRow b P univ) : IsFiniteMeasure (sourcePartial b P r) :=
  inferInstanceAs (IsFiniteMeasure ((P r.row).restrict r.patch))

theorem sourcePartial_exists_AC (P : Y → Measure X) [∀ y, IsFiniteMeasure (P y)]
    {p : X → B} (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
    (hm : ∀ y, (P y).map p = m) (hFill : ACCompleteLiftFamily P p m)
    (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν) (hnz : ν ≠ 0) :
    ∃ r : SupportedPartialRow (measurablePullbackBase hp) P univ,
      sourcePartial (measurablePullbackBase hp) P r ≠ 0 ∧ sourcePartial (measurablePullbackBase hp) P r ≪ ν := by
  have hex : ∃ y, ν ⊓ P y ≠ 0 := by
    by_contra! h
    obtain ⟨J,hJ,hAC⟩ := hν
    let := hJ.to_subtype
    have hs : ν ⟂ₘ Measure.sum (fun j : J => P j.1) := Measure.MutuallySingular.sum_right.mpr
      (fun j => Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr (h j.1)))
    have hn : ν ⟂ₘ ν := hs.mono_ac (Measure.AbsolutelyContinuous.refl ν) hAC
    apply hnz
    change ν = ⊥
    simpa only [inf_idem] using (Measure.mutuallySingular_iff_disjoint.mp hn).eq_bot
  obtain ⟨y,hy⟩ := hex
  let v := ν ⊓ P y
  let : IsFiniteMeasure v := isFiniteMeasure_of_le ν inf_le_left
  have hv : v ≤ P y := inf_le_right
  have hle : v.map p ≤ m := (Measure.map_mono hv hp).trans_eq (hm y)
  obtain ⟨hmap,hrestrict,hac⟩ := normalizedPartialRow_fill hp hle hv (hm y)
  obtain ⟨z,hz⟩ := hFill y _ hac hmap
  let A := partialRowPatch v p m
  have hA : MeasurableSet[(measurablePullbackBase hp).sigma] (p ⁻¹' A) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨A, partialRowPatch_measurable v p m, rfl⟩
  let r : SupportedPartialRow (measurablePullbackBase hp) P univ := ⟨p ⁻¹' A,hA,z,by simp⟩
  have he : sourcePartial (measurablePullbackBase hp) P r = normalizedPartialRow v p m :=
    (congrArg (fun q : Measure X => q.restrict (p ⁻¹' A)) hz).trans hrestrict
  refine ⟨r, ?_, ?_⟩
  · intro h0
    have hrec := normalizedPartialRow_recover hp hle
    rw [← he, h0] at hrec
    have he0 : (0 : Measure X).withDensity (clippedBaseDensity v p m ∘ p) = 0 := by
      ext C hC
      rw [withDensity_apply _ hC, Measure.restrict_zero, lintegral_zero_measure]
      rfl
    exact hy (hrec.symm.trans he0)
  · rw [he]
    exact (normalizedPartialRow_absolutelyContinuous v p m).trans
      (Measure.absolutelyContinuous_of_le inf_le_left)

theorem maximalDisjointPartialRows_spanning {b : BaseSigma X} (P : Y → Measure X) [∀ y, IsFiniteMeasure (P y)]
    (ha : ∀ (ν : Measure X) [IsFiniteMeasure ν], CountablyGeneratedAC P ν → ν ≠ 0 →
      ∃ r : SupportedPartialRow b P univ, sourcePartial b P r ≠ 0 ∧ sourcePartial b P r ≪ ν)
    (S₀ : Set (SupportedPartialRow b P univ))
    (hn₀ : ∀ r ∈ S₀, sourcePartial b P r ≠ 0)
    (hs₀ : S₀.Pairwise (Function.onFun Measure.MutuallySingular (sourcePartial b P))) :
    ∃ (S : Set (SupportedPartialRow b P univ)), S₀ ⊆ S ∧
      (∀ r ∈ S, sourcePartial b P r ≠ 0) ∧
      S.Pairwise (Function.onFun Measure.MutuallySingular (sourcePartial b P)) ∧
      ∀ (ν : Measure X) [IsFiniteMeasure ν], CountablyGeneratedAC P ν →
        CountablyGeneratedAC (fun j : S => sourcePartial b P j.1) ν := by
  let r := sourcePartial b P
  let M := {S : Set (SupportedPartialRow b P univ) |
    (∀ s ∈ S, r s ≠ 0) ∧ S.Pairwise (Function.onFun Measure.MutuallySingular r)}
  have hz (c : Set (Set (SupportedPartialRow b P univ))) (hc : c ⊆ M)
      (hchain : IsChain (fun a b => a ⊆ b) c) (_ : c.Nonempty) :
      ∃ ub ∈ M, ∀ s ∈ c, s ⊆ ub := by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro s hs
      obtain ⟨A,hA,hsA⟩ := Set.mem_sUnion.mp hs
      exact (hc hA).1 s hsA
    · intro s hs t ht hne
      obtain ⟨A,hA,hsA⟩ := Set.mem_sUnion.mp hs
      obtain ⟨B,hB,htB⟩ := Set.mem_sUnion.mp ht
      rcases hchain.total hA hB with hab | hba
      · exact (hc hB).2 (hab hsA) htB hne
      · exact (hc hA).2 hsA (hba htB) hne
  obtain ⟨S,hsub,hmax⟩ := zorn_subset_nonempty M hz S₀ ⟨hn₀,hs₀⟩
  refine ⟨S,hsub,hmax.1.1,hmax.1.2,?_⟩
  intro ν _ hν
  let G (s : S) := r s.1
  let u := finiteBandRest G ν
  let : IsFiniteMeasure u := isFiniteMeasure_of_le ν (finiteBandRest_le G ν)
  have hu : u = 0 := by
    by_contra hne
    obtain ⟨s,hs,hAC⟩ := ha u (hν.mono (finiteBandRest_le G ν)) hne
    have hsing (t : SupportedPartialRow b P univ) (ht : t ∈ S) : r s ⟂ₘ r t :=
      (finiteBandRest_singular G ν ⟨t,ht⟩).mono_ac hAC (Measure.AbsolutelyContinuous.refl _)
    have hin : insert s S ∈ M := by
      refine ⟨?_, Set.pairwise_insert.mpr ⟨hmax.1.2,fun t ht _ => ⟨hsing t ht,(hsing t ht).symm⟩⟩⟩
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · exact hs
      · exact hmax.1.1 _ ht
    have hss : s ∈ S := hmax.2 hin (Set.subset_insert s S) (Set.mem_insert s S)
    apply hs
    change r s = ⊥
    simpa only [inf_idem] using (Measure.mutuallySingular_iff_disjoint.mp (hsing s hss)).eq_bot
  have he := finiteBandPart_add_rest G ν
  change finiteBandPart G ν + u = ν at he
  rw [hu, add_zero] at he
  exact he ▸ finiteBandPart_mem G ν

#print axioms sourcePartial_exists_AC
#print axioms maximalDisjointPartialRows_spanning
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y I B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
variable {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (T y)]
variable {D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X}
set_option maxHeartbeats 600000

theorem disjointRNSection_row_indicator (hD : OriginalEventDecoderSpec b P T D)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)]
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular (decodedPrincipalRows hD θ)))
    (i : I) {C : Set X} (hC : MeasurableSet C) :
    letI := originalDecoder_isFiniteMeasure hD (θ i)
    disjointRNSection hD θ ((D (θ i)).restrict C) =
      recoveredBandProjection (eventBandReadoutFamily b P T C) (θ i) := by
  let r := decodedPrincipalRows hD θ
  let ν := (r i).restrict C
  let : IsFiniteMeasure (D (θ i)) := originalDecoder_isFiniteMeasure hD (θ i)
  have hi : principalRowPiece r ν i = ν := by
    apply le_antisymm (finiteBandPart_le _ _)
    exact finiteBandPart_greatest (fun _ : Unit => r i)
      ((CountablyGeneratedAC.generator (fun _ : Unit => r i) ()).mono Measure.restrict_le_self) le_rfl
  have hz (j : I) (hji : j ≠ i) : principalRowPiece r ν j = 0 := by
    apply finiteBandPart_eq_zero_of_singular
    intro _
    exact (hdis hji.symm).restrict C
  ext H hH
  change disjointRNSection hD θ ν H = _
  rw [disjointRNSection, Measure.sum_apply _ hH, tsum_eq_single i]
  · rw [hi]
    exact congrArg (fun σ : Measure Ω => σ H) (principalRNSection_indicator hD (θ i) hC)
  · intro j hji
    rw [hz j hji]
    have he : principalRNSection hD (θ j) (0 : Measure X) = 0 :=
      Measure.measure_univ_eq_zero.mp (principalRNSection_mass hD
        (Measure.absolutelyContinuous_of_le (bot_le : (⊥ : Measure X) ≤ D (θ j))))
    rw [he]
    rfl


/-- A positive finite-measure section of the actual decoder, on the full
source band, extending the prescribed disjoint partial rows. -/
structure OriginalPositiveSectionSpec (b : BaseSigma X) (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    (S₀ : Set (SupportedPartialRow b P univ))
    (D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X)
    (F : (ν : Measure X) → [IsFiniteMeasure ν] → Measure Ω) : Prop where
  finite : ∀ (ν : Measure X) [IsFiniteMeasure ν], CountablyGeneratedAC P ν → IsFiniteMeasure (F ν)
  mass : ∀ (ν : Measure X) [IsFiniteMeasure ν], CountablyGeneratedAC P ν → (F ν) univ = ν univ
  image : ∀ (ν : Measure X) [IsFiniteMeasure ν], CountablyGeneratedAC P ν → CountablyGeneratedAC T (F ν)
  recover : ∀ (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν), @D (F ν) (finite ν hν) = ν
  add : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν], F (μ + ν) = F μ + F ν
  smul : ∀ (c : ℝ≥0) (μ : Measure X) [IsFiniteMeasure μ], F (c • μ) = c • F μ
  inf : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    CountablyGeneratedAC P μ → CountablyGeneratedAC P ν →
    letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
    F (μ ⊓ ν) = F μ ⊓ F ν
  prescribedIndicators : ∀ r ∈ S₀, ∀ {C : Set X}, MeasurableSet C →
    F ((sourcePartial b P r).restrict C) =
      recoveredBandProjection (eventBandReadoutFamily b P T C)
        (recoveredBandProjection (cutChanges P T r.patch) (T r.row))

/-- Actual full positive-cone section, after choosing the maximal
disjoint family extending the specified partial rows. -/
theorem original_positive_section_of_branching_isometry (P : Y → Measure X)
    [∀ y, IsFiniteMeasure (P y)] {p : X → B} (hp : Measurable p) (m : Measure B)
    [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m) (hFill : ACCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hs : SingularRowsOnCuts (measurablePullbackBase hp) P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hMass : ∀ y, T y univ = P y univ)
    (S₀ : Set (SupportedPartialRow (measurablePullbackBase hp) P univ))
    (hn₀ : ∀ r ∈ S₀, sourcePartial (measurablePullbackBase hp) P r ≠ 0)
    (hs₀ : S₀.Pairwise (Function.onFun Measure.MutuallySingular (sourcePartial (measurablePullbackBase hp) P))) :
    ∃ (D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X)
      (F : (ν : Measure X) → [IsFiniteMeasure ν] → Measure Ω),
      OriginalEventDecoderSpec (measurablePullbackBase hp) P T D ∧
      OriginalPositiveSectionSpec (measurablePullbackBase hp) P T S₀ D F := by

  obtain ⟨D,hD⟩ := original_event_decoder_of_branching_isometry P hp m hm hFill hF hs T hT hMass
  obtain ⟨S,hS₀,_,hS,hspan⟩ := maximalDisjointPartialRows_spanning P
    (sourcePartial_exists_AC P hp m hm hFill) S₀ hn₀ hs₀
  let b := measurablePullbackBase hp
  let θ (s : S) := recoveredBandProjection (cutChanges P T s.1.patch) (T s.1.row)
  let : ∀ s, IsFiniteMeasure (θ s) := fun _ => inferInstanceAs (IsFiniteMeasure (recoveredBandProjection _ _))
  have hθ (s : S) : CountablyGeneratedAC T (θ s) :=
    (CountablyGeneratedAC.generator T s.1.row).mono (sSup_le (fun _ h => h.1))
  have he (s : S) : D (θ s) = sourcePartial b P s.1 := by
    let hc := complementaryCutSingular_of_isometry hF T hT
    let hRead := cutMassReadout_of_branching_isometry hF T hT hMass
      (measurablePullbackBase_common_marginal hp m hm) hs
    let hW := eventOverlapWitness_of_ACCompleteLiftFamily P hp m hm hFill
    have hc' : MeasurableSet s.1.patch := b.below _ s.1.measurablePatch
    have hcan : eventBandReadoutFamily b P T s.1.patch = eventBandGenerators b P T s.1.patch :=
      funext (fun r => recoveredBandProjection_eq (cutChanges P T r.patch) (T r.row))
    have hm' : recoveredBandProjection (eventBandReadoutFamily b P T s.1.patch) (T s.1.row) = θ s := by
      dsimp only [θ]
      rw [hcan, recoveredBandProjection_eq, recoveredBandProjection_eq]
      exact originalEventBand_eq_baseCut hF hc hT hRead hMass hW s.1.measurablePatch _
    exact (finiteDecoder_congr (D := D) _ _ hm').symm.trans
      ((hD.restrict (T s.1.row) hc').trans
        (congrArg (fun q : Measure X => q.restrict s.1.patch) (hD.recover s.1.row)))
  have hrows : decodedPrincipalRows hD θ = fun s : S => sourcePartial b P s.1 := funext he
  have hd : Pairwise (Function.onFun Measure.MutuallySingular (decodedPrincipalRows hD θ)) := by
    rw [hrows]
    intro i j hij
    exact hS i.2 j.2 (fun e => hij (Subtype.ext e))
  have hcover (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν) :
      CountablyGeneratedAC (decodedPrincipalRows hD θ) ν := by
    rw [hrows]
    exact hspan ν hν
  let F (ν : Measure X) [IsFiniteMeasure ν] := disjointRNSection hD θ ν
  refine ⟨D,F,hD,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro ν _ hν
    exact disjointRNSection_finite hD θ hd ν (hcover ν hν)
  · intro ν _ hν
    exact disjointRNSection_mass hD θ hd ν (hcover ν hν)
  · intro ν _ hν
    exact disjointRNSection_mem_image hD θ hθ hd ν (hcover ν hν)
  · intro ν _ hν
    exact disjointRNSection_recovers hD θ hd ν (hcover ν hν)
  · intro μ ν _ _
    exact disjointRNSection_add hD θ μ ν
  · intro c μ _
    exact disjointRNSection_smul hD θ c μ
  · intro μ ν _ _ hμ hν
    exact disjointRNSection_inf hD θ hθ hd (hcover μ hμ) (hcover ν hν)
  · intro r hr C hC
    let i : S := ⟨r,hS₀ hr⟩
    let : IsFiniteMeasure (D (θ i)) := originalDecoder_isFiniteMeasure hD (θ i)
    have hCongr (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] (e : α = β) : F α = F β := by
      subst β
      rfl
    exact (hCongr _ _ (congrArg (fun σ : Measure X => σ.restrict C) (he i).symm)).trans
      (disjointRNSection_row_indicator hD θ hd i hC)

#print axioms original_positive_section_of_branching_isometry
end InvariantsAndUniversality.MeasureGeometry


open MeasureTheory Set
open scoped ENNReal NNReal
namespace InvariantsAndUniversality.MeasureGeometry
variable {X Ω I K : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
set_option maxHeartbeats 600000

theorem CountablyGeneratedAC.zero (G : I → Measure X) :
    CountablyGeneratedAC G (0 : Measure X) := by
  refine ⟨∅, countable_empty, ?_⟩
  intro A _
  rfl

theorem finite_toSignedMeasure_injective {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : μ.toSignedMeasure = ν.toSignedMeasure) : μ = ν := by
  ext C hC
  have hr := congrArg (fun s : SignedMeasure X => s C) h
  simp only [Measure.toSignedMeasure_apply, hC, ↓reduceIte] at hr
  have he := congrArg ENNReal.ofReal hr
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ C),
    ENNReal.ofReal_toReal (measure_ne_top ν C)] using he

theorem signed_parts_sum (G : I → Measure X) (s : SignedMeasure X) :
    CountablyGeneratedAC G s.totalVariation ↔
      CountablyGeneratedAC G s.toJordanDecomposition.posPart ∧
      CountablyGeneratedAC G s.toJordanDecomposition.negPart := by
  change CountablyGeneratedAC G (s.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart) ↔ _
  exact ⟨fun h => ⟨h.mono (Measure.le_add_right le_rfl), h.mono (Measure.le_add_left le_rfl)⟩,
    fun h => h.1.add h.2⟩

theorem signed_eq_diff_parts (s : SignedMeasure X) :
    s = s.toJordanDecomposition.posPart.toSignedMeasure - s.toJordanDecomposition.negPart.toSignedMeasure :=
  (SignedMeasure.toSignedMeasure_toJordanDecomposition s).symm

theorem signed_mem_of_diff (G : I → Measure X) (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : CountablyGeneratedAC G μ) (hν : CountablyGeneratedAC G ν) :
    CountablyGeneratedAC G (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation := by
  apply (signed_parts_sum G _).mpr
  rw [Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact ⟨hμ.mono Measure.sub_le, hν.mono Measure.sub_le⟩

theorem signed_generated_add (G : I → Measure X) {s t : SignedMeasure X}
    (hs : CountablyGeneratedAC G s.totalVariation)
    (ht : CountablyGeneratedAC G t.totalVariation) :
    CountablyGeneratedAC G (s + t).totalVariation := by
  obtain ⟨hsp,hsn⟩ := (signed_parts_sum G s).mp hs
  obtain ⟨htp,htn⟩ := (signed_parts_sum G t).mp ht
  have e : s + t =
      (s.toJordanDecomposition.posPart + t.toJordanDecomposition.posPart).toSignedMeasure -
      (s.toJordanDecomposition.negPart + t.toJordanDecomposition.negPart).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
      ← sub_add_sub_comm, ← signed_eq_diff_parts, ← signed_eq_diff_parts]
  rw [e]
  exact signed_mem_of_diff G _ _ (hsp.add htp) (hsn.add htn)

theorem signed_generated_smul (G : I → Measure X) (c : ℝ) {s : SignedMeasure X}
    (hs : CountablyGeneratedAC G s.totalVariation) :
    CountablyGeneratedAC G (c • s).totalVariation := by
  obtain ⟨hp,hn⟩ := (signed_parts_sum G s).mp hs
  apply (signed_parts_sum G _).mpr
  rw [SignedMeasure.toJordanDecomposition_smul_real]
  by_cases hc : 0 ≤ c
  · rw [JordanDecomposition.real_smul_nonneg _ _ hc,
      JordanDecomposition.smul_posPart, JordanDecomposition.smul_negPart]
    exact ⟨hp.smul _,hn.smul _⟩
  · rw [JordanDecomposition.real_smul_neg _ _ (lt_of_not_ge hc),
      JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart,
      JordanDecomposition.smul_posPart, JordanDecomposition.smul_negPart]
    exact ⟨hn.smul _,hp.smul _⟩

/-- The signed source band is characterized by countable domination
of total variation, not by any one spatial carrier. -/
def signedGeneratedBand (G : I → Measure X) : Submodule ℝ (SignedMeasure X) where
  carrier := {s | CountablyGeneratedAC G s.totalVariation}
  zero_mem' := by
    change CountablyGeneratedAC G ((0 : SignedMeasure X).totalVariation)
    rw [SignedMeasure.totalVariation_zero]
    exact CountablyGeneratedAC.zero G
  add_mem' := signed_generated_add G
  smul_mem' := signed_generated_smul G

theorem signedGeneratedBand_mem_iff (G : I → Measure X) (s : SignedMeasure X) :
    s ∈ signedGeneratedBand G ↔ CountablyGeneratedAC G s.totalVariation := Iff.rfl

theorem signed_diff_mem (G : I → Measure X) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : CountablyGeneratedAC G μ) (hν : CountablyGeneratedAC G ν) :
    μ.toSignedMeasure - ν.toSignedMeasure ∈ signedGeneratedBand G :=
  signed_mem_of_diff G μ ν hμ hν

theorem signed_toSignedMeasure_mem (G : I → Measure X) (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : CountablyGeneratedAC G μ) : μ.toSignedMeasure ∈ signedGeneratedBand G := by
  have he := signed_diff_mem G μ 0 hμ (CountablyGeneratedAC.zero G)
  simpa only [Measure.toSignedMeasure_zero, sub_zero] using he

#print axioms signedGeneratedBand
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {X Ω I K : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
set_option maxHeartbeats 600000

/-- The exact inputs for extending the finite positive cone map of one
generated measure band to signed measures. -/
structure PositiveBandArrow (G : I → Measure X) (H : K → Measure Ω) where
  map : (μ : Measure X) → [IsFiniteMeasure μ] → Measure Ω
  finite : ∀ (μ : Measure X) [IsFiniteMeasure μ], CountablyGeneratedAC G μ → IsFiniteMeasure (map μ)
  mem : ∀ (μ : Measure X) [IsFiniteMeasure μ], CountablyGeneratedAC G μ → CountablyGeneratedAC H (map μ)
  add : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν], map (μ + ν) = map μ + map ν
  smul : ∀ (c : ℝ≥0) (μ : Measure X) [IsFiniteMeasure μ], map (c • μ) = c • map μ

variable {G : I → Measure X} {H : K → Measure Ω} (A : PositiveBandArrow G H)

theorem PositiveBandArrow.zero : A.map (0 : Measure X) = 0 := by
  have h := A.smul 0 (0 : Measure X)
  simpa only [zero_smul] using h

noncomputable def PositiveBandArrow.asSigned (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : CountablyGeneratedAC G μ) : SignedMeasure Ω :=
  @Measure.toSignedMeasure _ _ (A.map μ) (A.finite μ hμ)

theorem finite_signed_conversion_congr {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : μ = ν) : μ.toSignedMeasure = ν.toSignedMeasure := by subst ν; rfl

theorem PositiveBandArrow.asSigned_congr {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : CountablyGeneratedAC G μ) (hν : CountablyGeneratedAC G ν) (e : μ = ν) :
    A.asSigned μ hμ = A.asSigned ν hν := by subst ν; rfl

theorem PositiveBandArrow.asSigned_add (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : CountablyGeneratedAC G μ) (hν : CountablyGeneratedAC G ν) :
    A.asSigned (μ + ν) (hμ.add hν) = A.asSigned μ hμ + A.asSigned ν hν := by
  let := A.finite μ hμ
  let := A.finite ν hν
  let := A.finite (μ + ν) (hμ.add hν)
  exact (finite_signed_conversion_congr (A.add μ ν)).trans (Measure.toSignedMeasure_add (A.map μ) (A.map ν))

theorem PositiveBandArrow.asSigned_smul (c : ℝ≥0) (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : CountablyGeneratedAC G μ) :
    A.asSigned (c • μ) (hμ.smul (c : ℝ≥0∞)) = c • A.asSigned μ hμ := by
  let := A.finite μ hμ
  let := A.finite (c • μ) (hμ.smul (c : ℝ≥0∞))
  exact (finite_signed_conversion_congr (A.smul c μ)).trans (Measure.toSignedMeasure_smul (A.map μ) c)

theorem PositiveBandArrow.asSigned_zero : A.asSigned (0 : Measure X) (CountablyGeneratedAC.zero G) = 0 := by
  let := A.finite 0 (CountablyGeneratedAC.zero G)
  exact (finite_signed_conversion_congr A.zero).trans Measure.toSignedMeasure_zero

noncomputable def PositiveBandArrow.signedVal (s : signedGeneratedBand G) : SignedMeasure Ω :=
  A.asSigned s.1.toJordanDecomposition.posPart ((signed_parts_sum G s.1).mp s.2).1 -
    A.asSigned s.1.toJordanDecomposition.negPart ((signed_parts_sum G s.1).mp s.2).2

/-- The Jordan extension agrees with any positive difference
representation, by cross-sum cancellation. -/
theorem PositiveBandArrow.signedVal_diff (s : signedGeneratedBand G)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : CountablyGeneratedAC G μ) (hν : CountablyGeneratedAC G ν)
    (e : s.1 = μ.toSignedMeasure - ν.toSignedMeasure) :
    A.signedVal s = A.asSigned μ hμ - A.asSigned ν hν := by
  let p := s.1.toJordanDecomposition.posPart
  let n := s.1.toJordanDecomposition.negPart
  have hp := ((signed_parts_sum G s.1).mp s.2).1
  have hn := ((signed_parts_sum G s.1).mp s.2).2
  have hcross := sub_eq_sub_iff_add_eq_add.mp ((signed_eq_diff_parts s.1).symm.trans e)
  have he : p + ν = μ + n := finite_toSignedMeasure_injective
    ((Measure.toSignedMeasure_add p ν).trans (hcross.trans (Measure.toSignedMeasure_add μ n).symm))
  change A.asSigned p hp - A.asSigned n hn = _
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact (A.asSigned_add p ν hp hν).symm.trans
    ((A.asSigned_congr (hp.add hν) (hμ.add hn) he).trans (A.asSigned_add μ n hμ hn))

theorem PositiveBandArrow.signedVal_mem (s : signedGeneratedBand G) :
    A.signedVal s ∈ signedGeneratedBand H := by
  let p := s.1.toJordanDecomposition.posPart
  let n := s.1.toJordanDecomposition.negPart
  let hp := ((signed_parts_sum G s.1).mp s.2).1
  let hn := ((signed_parts_sum G s.1).mp s.2).2
  let := A.finite p hp
  let := A.finite n hn
  exact signed_diff_mem H (A.map p) (A.map n) (A.mem p hp) (A.mem n hn)

theorem PositiveBandArrow.signedVal_add (s t : signedGeneratedBand G) :
    A.signedVal (s + t) = A.signedVal s + A.signedVal t := by
  let ps := s.1.toJordanDecomposition.posPart
  let ns := s.1.toJordanDecomposition.negPart
  let pt := t.1.toJordanDecomposition.posPart
  let nt := t.1.toJordanDecomposition.negPart
  have hs := (signed_parts_sum G s.1).mp s.2
  have ht := (signed_parts_sum G t.1).mp t.2
  have e : (s + t : signedGeneratedBand G).1 = (ps + pt).toSignedMeasure - (ns + nt).toSignedMeasure := by
    change s.1 + t.1 = _
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, ← sub_add_sub_comm]
    exact congrArg₂ (· + ·) (signed_eq_diff_parts s.1) (signed_eq_diff_parts t.1)
  rw [A.signedVal_diff (s + t) (ps + pt) (ns + nt) (hs.1.add ht.1) (hs.2.add ht.2) e,
    A.asSigned_add, A.asSigned_add]
  change _ = (A.asSigned ps hs.1 - A.asSigned ns hs.2) + (A.asSigned pt ht.1 - A.asSigned nt ht.2)
  rw [sub_add_sub_comm]

theorem PositiveBandArrow.signedVal_smul_nnreal (c : ℝ≥0) (s : signedGeneratedBand G) :
    A.signedVal ((c : ℝ) • s) = (c : ℝ) • A.signedVal s := by
  let p := s.1.toJordanDecomposition.posPart
  let n := s.1.toJordanDecomposition.negPart
  have hs := (signed_parts_sum G s.1).mp s.2
  have e : ((c : ℝ) • s : signedGeneratedBand G).1 =
      (c • p).toSignedMeasure - (c • n).toSignedMeasure := by
    change (c : ℝ) • s.1 = _
    rw [Measure.toSignedMeasure_smul, Measure.toSignedMeasure_smul]
    change (c : ℝ) • s.1 = (c : ℝ) • p.toSignedMeasure - (c : ℝ) • n.toSignedMeasure
    exact (congrArg (fun q : SignedMeasure X => (c : ℝ) • q) (signed_eq_diff_parts s.1)).trans
      (smul_sub (c : ℝ) p.toSignedMeasure n.toSignedMeasure)
  rw [A.signedVal_diff _ (c • p) (c • n) (hs.1.smul (c : ℝ≥0∞)) (hs.2.smul (c : ℝ≥0∞)) e,
    A.asSigned_smul, A.asSigned_smul]
  change (c : ℝ) • A.asSigned p hs.1 - (c : ℝ) • A.asSigned n hs.2 =
    (c : ℝ) • (A.asSigned p hs.1 - A.asSigned n hs.2)
  exact (smul_sub _ _ _).symm

theorem PositiveBandArrow.signedVal_neg (s : signedGeneratedBand G) :
    A.signedVal (-s) = -A.signedVal s := by
  have hs := (signed_parts_sum G s.1).mp s.2
  have e : (-s : signedGeneratedBand G).1 =
      s.1.toJordanDecomposition.negPart.toSignedMeasure - s.1.toJordanDecomposition.posPart.toSignedMeasure := by
    change -s.1 = _
    rw [← neg_sub]
    exact congrArg Neg.neg (signed_eq_diff_parts s.1)
  rw [A.signedVal_diff _ _ _ hs.2 hs.1 e]
  exact (neg_sub _ _).symm

theorem PositiveBandArrow.signedVal_smul (c : ℝ) (s : signedGeneratedBand G) :
    A.signedVal (c • s) = c • A.signedVal s := by
  by_cases hc : 0 ≤ c
  · conv => enter [1,2,1]; rw [← Real.coe_toNNReal c hc]
    rw [A.signedVal_smul_nnreal, Real.coe_toNNReal c hc]
  · have hd : 0 ≤ -c := neg_nonneg.mpr (le_of_not_ge hc)
    have he : c • s = -(((-c).toNNReal : ℝ) • s) := by
      rw [Real.coe_toNNReal _ hd]
      apply Subtype.ext
      change c • s.1 = -(-c • s.1)
      exact ((congrArg Neg.neg (neg_smul c s.1)).trans (neg_neg _)).symm
    rw [he, A.signedVal_neg, A.signedVal_smul_nnreal, Real.coe_toNNReal _ hd]
    exact (congrArg Neg.neg (neg_smul c (A.signedVal s))).trans (neg_neg _)

/-- The signed extension is linear on the generated band. -/
noncomputable def PositiveBandArrow.toSignedLinear : signedGeneratedBand G →ₗ[ℝ] signedGeneratedBand H where
  toFun s := ⟨A.signedVal s, A.signedVal_mem s⟩
  map_add' s t := Subtype.ext (A.signedVal_add s t)
  map_smul' c s := Subtype.ext (A.signedVal_smul c s)

theorem PositiveBandArrow.signedVal_positive (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : CountablyGeneratedAC G μ) :
    A.signedVal ⟨μ.toSignedMeasure, signed_toSignedMeasure_mem G μ hμ⟩ = A.asSigned μ hμ := by
  have e : μ.toSignedMeasure = μ.toSignedMeasure - (0 : Measure X).toSignedMeasure := by
    rw [Measure.toSignedMeasure_zero, sub_zero]
  rw [A.signedVal_diff _ μ 0 hμ (CountablyGeneratedAC.zero G) e, A.asSigned_zero, sub_zero]

#print axioms PositiveBandArrow.toSignedLinear
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
variable {X Ω I K : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {G : I → Measure X} {H : K → Measure Ω}
set_option maxHeartbeats 600000

theorem PositiveBandArrow.signedVal_recover (A : PositiveBandArrow G H) (B : PositiveBandArrow H G)
    (h : ∀ (μ : Measure X) [IsFiniteMeasure μ] (hμ : CountablyGeneratedAC G μ),
      letI := A.finite μ hμ
      B.map (A.map μ) = μ)
    (s : signedGeneratedBand G) :
    B.toSignedLinear (A.toSignedLinear s) = s := by
  let p := s.1.toJordanDecomposition.posPart
  let n := s.1.toJordanDecomposition.negPart
  let hp := ((signed_parts_sum G s.1).mp s.2).1
  let hn := ((signed_parts_sum G s.1).mp s.2).2
  let : IsFiniteMeasure (A.map p) := A.finite p hp
  let : IsFiniteMeasure (A.map n) := A.finite n hn
  let : IsFiniteMeasure (B.map (A.map p)) := B.finite (A.map p) (A.mem p hp)
  let : IsFiniteMeasure (B.map (A.map n)) := B.finite (A.map n) (A.mem n hn)
  apply Subtype.ext
  change B.signedVal (A.toSignedLinear s) = s.1
  rw [B.signedVal_diff (A.toSignedLinear s) (A.map p) (A.map n) (A.mem p hp) (A.mem n hn) rfl]
  change (B.map (A.map p)).toSignedMeasure - (B.map (A.map n)).toSignedMeasure = s.1
  exact (congrArg₂ (· - ·) (finite_signed_conversion_congr (h p hp))
    (finite_signed_conversion_congr (h n hn))).trans (signed_eq_diff_parts s.1).symm

theorem PositiveBandArrow.signedVal_Jordan (A : PositiveBandArrow G H)
    (hd : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      CountablyGeneratedAC G μ → CountablyGeneratedAC G ν → μ ⟂ₘ ν → A.map μ ⟂ₘ A.map ν)
    (s : signedGeneratedBand G) :
    (A.signedVal s).toJordanDecomposition.posPart = A.map s.1.toJordanDecomposition.posPart ∧
      (A.signedVal s).toJordanDecomposition.negPart = A.map s.1.toJordanDecomposition.negPart := by
  let p := s.1.toJordanDecomposition.posPart
  let n := s.1.toJordanDecomposition.negPart
  let hp := ((signed_parts_sum G s.1).mp s.2).1
  let hn := ((signed_parts_sum G s.1).mp s.2).2
  let : IsFiniteMeasure (A.map p) := A.finite p hp
  let : IsFiniteMeasure (A.map n) := A.finite n hn
  let J : JordanDecomposition Ω := ⟨A.map p,A.map n,
    hd p n hp hn s.1.toJordanDecomposition.mutuallySingular⟩
  have he : (A.signedVal s).toJordanDecomposition = J := SignedMeasure.toJordanDecomposition_eq rfl
  exact ⟨congrArg JordanDecomposition.posPart he,congrArg JordanDecomposition.negPart he⟩

theorem PositiveBandArrow.signedVal_totalVariation (A : PositiveBandArrow G H)
    (hd : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      CountablyGeneratedAC G μ → CountablyGeneratedAC G ν → μ ⟂ₘ ν → A.map μ ⟂ₘ A.map ν)
    (hm : ∀ (μ : Measure X) [IsFiniteMeasure μ], CountablyGeneratedAC G μ → A.map μ univ = μ univ)
    (s : signedGeneratedBand G) :
    (A.signedVal s).totalVariation univ = s.1.totalVariation univ := by
  have hs := (signed_parts_sum G s.1).mp s.2
  have hj := A.signedVal_Jordan hd s
  change ((A.signedVal s).toJordanDecomposition.posPart + (A.signedVal s).toJordanDecomposition.negPart) univ =
    (s.1.toJordanDecomposition.posPart + s.1.toJordanDecomposition.negPart) univ
  rw [hj.1,hj.2, Measure.add_apply, Measure.add_apply, hm _ hs.1, hm _ hs.2]

theorem PositiveBandArrow.signedVal_totalVariation_le (A : PositiveBandArrow G H)
    (hm : ∀ (μ : Measure X) [IsFiniteMeasure μ], CountablyGeneratedAC G μ → A.map μ univ ≤ μ univ)
    (s : signedGeneratedBand G) :
    (A.signedVal s).totalVariation univ ≤ s.1.totalVariation univ := by
  let p := s.1.toJordanDecomposition.posPart
  let n := s.1.toJordanDecomposition.negPart
  have hs := (signed_parts_sum G s.1).mp s.2
  let : IsFiniteMeasure (A.map p) := A.finite p hs.1
  let : IsFiniteMeasure (A.map n) := A.finite n hs.2
  change ((A.map p).toSignedMeasure - (A.map n).toSignedMeasure).totalVariation univ ≤ (p + n) univ
  change (((A.map p).toSignedMeasure - (A.map n).toSignedMeasure).toJordanDecomposition.posPart +
    ((A.map p).toSignedMeasure - (A.map n).toSignedMeasure).toJordanDecomposition.negPart) univ ≤ (p + n) univ
  rw [Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart,
    Measure.add_apply, Measure.add_apply]
  exact add_le_add ((Measure.sub_le univ).trans (hm p hs.1))
    ((Measure.sub_le univ).trans (hm n hs.2))

theorem PositiveBandArrow.toSignedLinear_distance (A : PositiveBandArrow G H)
    (hd : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      CountablyGeneratedAC G μ → CountablyGeneratedAC G ν → μ ⟂ₘ ν → A.map μ ⟂ₘ A.map ν)
    (hm : ∀ (μ : Measure X) [IsFiniteMeasure μ], CountablyGeneratedAC G μ → A.map μ univ = μ univ)
    (s t : signedGeneratedBand G) :
    ((A.toSignedLinear s).1 - (A.toSignedLinear t).1).totalVariation univ =
      (s.1 - t.1).totalVariation univ := by
  have ha := congrArg (fun q : signedGeneratedBand H => q.1.totalVariation univ)
    (map_sub A.toSignedLinear s t)
  exact ha.symm.trans (A.signedVal_totalVariation hd hm (s - t))

#print axioms PositiveBandArrow.signedVal_Jordan
#print axioms PositiveBandArrow.toSignedLinear_distance
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y → Measure X} {T : Y → Measure Ω}
set_option maxHeartbeats 600000

variable {b : BaseSigma X} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X}
variable {F : (ν : Measure X) → [IsFiniteMeasure ν] → Measure Ω}
variable {S₀ : Set (SupportedPartialRow b P univ)}

/-- Does not assert a uniqueness theorem about positive or signed decoders. -/
structure OriginalSignedSectionSpec
    (hD : OriginalEventDecoderSpec b P T D) (hF : OriginalPositiveSectionSpec b P T S₀ D F)
    (SD : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P)
    (SF : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T) : Prop where
  decoderPositive : ∀ (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : CountablyGeneratedAC T μ),
    (SD ⟨μ.toSignedMeasure,signed_toSignedMeasure_mem T μ hμ⟩).1 =
      @Measure.toSignedMeasure _ _ (D μ) (originalDecoder_isFiniteMeasure hD μ)
  sectionPositive : ∀ (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν),
    (SF ⟨ν.toSignedMeasure,signed_toSignedMeasure_mem P ν hν⟩).1 =
      @Measure.toSignedMeasure _ _ (F ν) (hF.finite ν hν)
  recover : ∀ s, SD (SF s) = s
  sectionJordan : ∀ s,
    (SF s).1.toJordanDecomposition.posPart = F s.1.toJordanDecomposition.posPart ∧
    (SF s).1.toJordanDecomposition.negPart = F s.1.toJordanDecomposition.negPart
  sectionTV : ∀ s, (SF s).1.totalVariation univ = s.1.totalVariation univ
  sectionTVDistance : ∀ s t, ((SF s).1 - (SF t).1).totalVariation univ = (s.1 - t.1).totalVariation univ
  decoderTVBound : ∀ s, (SD s).1.totalVariation univ ≤ s.1.totalVariation univ

theorem originalSignedSection_of_positive
    (hD : OriginalEventDecoderSpec b P T D) (hF : OriginalPositiveSectionSpec b P T S₀ D F) :
    ∃ (SD : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P)
      (SF : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T),
      OriginalSignedSectionSpec hD hF SD SF := by
  let A : PositiveBandArrow P T := ⟨F,hF.finite,hF.image,hF.add,hF.smul⟩
  let B : PositiveBandArrow T P := ⟨D,fun μ _ _ => originalDecoder_isFiniteMeasure hD μ,
    hD.sourceBand,hD.add,hD.smul⟩
  have hd (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : CountablyGeneratedAC P μ) (hν : CountablyGeneratedAC P ν) (hmn : μ ⟂ₘ ν) :
      A.map μ ⟂ₘ A.map ν := by
    have h0 : μ ⊓ ν = 0 := (Measure.mutuallySingular_iff_disjoint.mp hmn).eq_bot
    let : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
    have hcon (u v : Measure X) [IsFiniteMeasure u] [IsFiniteMeasure v] (e : u = v) :
        F u = F v := by subst v; rfl
    apply Measure.mutuallySingular_iff_disjoint.mpr
    apply disjoint_iff.mpr
    change F μ ⊓ F ν = 0
    exact (hF.inf μ ν hμ hν).symm.trans ((hcon _ _ h0).trans A.zero)
  have hRec (μ : Measure X) [IsFiniteMeasure μ] (hμ : CountablyGeneratedAC P μ) :
      letI := A.finite μ hμ
      B.map (A.map μ) = μ := hF.recover μ hμ
  refine ⟨B.toSignedLinear,A.toSignedLinear,
    ⟨?_,?_,?_,A.signedVal_Jordan hd,A.signedVal_totalVariation hd hF.mass,
      A.toSignedLinear_distance hd hF.mass,?_⟩⟩
  · intro μ _ hμ
    exact B.signedVal_positive μ hμ
  · intro ν _ hν
    exact A.signedVal_positive ν hν
  · exact A.signedVal_recover B hRec
  · exact B.signedVal_totalVariation_le (fun μ _ hμ => (hD.imageMass μ hμ).le)

/-- The signed linear decoder and signed variation-isometric section
for the literal arbitrary-measurable branching setting of Chapter 11. -/
theorem original_signed_section_of_branching_isometry (P : Y → Measure X)
    [∀ y, IsFiniteMeasure (P y)] {p : X → B} (hp : Measurable p) (m : Measure B)
    [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m) (hFill : ACCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hs : SingularRowsOnCuts (measurablePullbackBase hp) P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hMass : ∀ y, T y univ = P y univ)
    (S₀ : Set (SupportedPartialRow (measurablePullbackBase hp) P univ))
    (hn₀ : ∀ r ∈ S₀, sourcePartial (measurablePullbackBase hp) P r ≠ 0)
    (hs₀ : S₀.Pairwise (Function.onFun Measure.MutuallySingular (sourcePartial (measurablePullbackBase hp) P))) :
    ∃ (D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X)
      (F : (ν : Measure X) → [IsFiniteMeasure ν] → Measure Ω)
      (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D)
      (hPositive : OriginalPositiveSectionSpec (measurablePullbackBase hp) P T S₀ D F)
      (SD : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P)
      (SF : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T),
      OriginalSignedSectionSpec hD hPositive SD SF := by
  obtain ⟨D,F,hD,hPositive⟩ :=
    original_positive_section_of_branching_isometry P hp m hm hFill hF hs T hT hMass S₀ hn₀ hs₀
  obtain ⟨SD,SF,hSigned⟩ := originalSignedSection_of_positive hD hPositive
  exact ⟨D,F,hD,hPositive,SD,SF,hSigned⟩

#print axioms original_signed_section_of_branching_isometry
end InvariantsAndUniversality.MeasureGeometry


open MeasureTheory Set
open scoped ENNReal NNReal
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y J : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X}
set_option maxHeartbeats 600000

instance finiteInf_measure (μ ν : Measure X) [IsFiniteMeasure μ] : IsFiniteMeasure (μ ⊓ ν) :=
  isFiniteMeasure_of_le μ inf_le_left

noncomputable instance iInf_finiteMeasure [Nonempty J] (μ : J → Measure X)
    [∀ j, IsFiniteMeasure (μ j)] : IsFiniteMeasure (⨅ j, μ j) :=
  isFiniteMeasure_of_le (μ (Classical.choice ‹Nonempty J›)) (iInf_le μ _)

theorem originalDecoder_meet_pair (hD : OriginalEventDecoderSpec b P T D)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hMass : ∀ y, T y univ = P y univ) (y z : Y) :
    D (T y ⊓ T z) = P y ⊓ P z := by
  have hh := hT y z
  unfold overlapDistance at hh
  rw [hMass y, sub_right_inj] at hh
  have hm : (T y ⊓ T z) univ = (P y ⊓ P z) univ := by
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal hh
  let : IsFiniteMeasure (D (T y ⊓ T z)) := originalDecoder_isFiniteMeasure hD _
  have hl : D (T y ⊓ T z) ≤ P y ⊓ P z := le_inf
    ((originalDecoder_mono hD inf_le_left).trans_eq (hD.recover y))
    ((originalDecoder_mono hD inf_le_right).trans_eq (hD.recover z))
  exact Measure.eq_of_le_of_measure_univ_eq hl
    ((hD.imageMass _ ((CountablyGeneratedAC.generator T y).mono inf_le_left)).trans hm)

theorem originalDecoder_local_pair_order (hD : OriginalEventDecoderSpec b P T D)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hMass : ∀ y, T y univ = P y univ) (y z : Y) {C : Set X} (hC : MeasurableSet C)
    (h : (P y).restrict C ≤ (P z).restrict C) :
    recoveredBandProjection (eventBandReadoutFamily b P T C) (T y) ≤ T z := by
  let G := eventBandReadoutFamily b P T C
  let w := recoveredBandProjection G (T y ⊓ T z)
  let u := recoveredBandProjection G (T y)
  have heFam : G = eventBandGenerators b P T C := funext (fun r =>
    recoveredBandProjection_eq (cutChanges P T r.patch) (T r.row))
  have hw : w ≤ T y ⊓ T z := sSup_le (fun _ h => h.1)
  have hu : u ≤ T y := sSup_le (fun _ h => h.1)
  have hlu : w ≤ u := by
    change recoveredBandProjection G (T y ⊓ T z) ≤ recoveredBandProjection G (T y)
    rw [heFam, recoveredBandProjection_eq, recoveredBandProjection_eq]
    apply finiteBandPart_greatest
    · exact finiteBandPart_mem _ _
    · exact (finiteBandPart_le _ _).trans inf_le_left
  have hdw : D w = (P y).restrict C := by
    rw [hD.restrict _ hC, originalDecoder_meet_pair hD hT hMass y z]
    apply le_antisymm (Measure.restrict_mono_measure inf_le_left _)
    have hS := hC
    apply Measure.le_iff.mpr
    intro E hE
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE]
    have he : (P y).restrict C ≤ P y ⊓ P z :=
      le_inf Measure.restrict_le_self (h.trans Measure.restrict_le_self)
    have hu := he (E ∩ C)
    rw [Measure.restrict_apply (hE.inter hC), inter_assoc, inter_self] at hu
    exact hu
  have hdu : D u = (P y).restrict C := (hD.restrict (T y) hC).trans
    (congrArg (fun q : Measure X => q.restrict C) (hD.recover y))
  have wMass := hD.imageMass w ((CountablyGeneratedAC.generator T y).mono (hw.trans inf_le_left))
  have uMass := hD.imageMass u ((CountablyGeneratedAC.generator T y).mono hu)
  have he : w = u := Measure.eq_of_le_of_measure_univ_eq hlu (wMass.symm.trans
    ((congrArg (fun σ : Measure X => σ univ) (hdw.trans hdu.symm)).trans uMass))
  change u ≤ T z
  exact he ▸ (hw.trans inf_le_right : w ≤ T z)

theorem finiteMeasure_sum_fintype [Fintype J] (μ : J → Measure X) [∀ j, IsFiniteMeasure (μ j)] :
    IsFiniteMeasure (Measure.sum μ) := by
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, lt_top_iff_ne_top]
  exact ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top _ _)

/-- The finite list result follows by choosing a least source density
at each point. Its event projection has exactly the same local order
in the host, without choosing a single spatial decoder. -/
theorem originalDecoder_finite_meet (hD : OriginalEventDecoderSpec b P T D)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hMass : ∀ y, T y univ = P y univ)
    [Fintype J] [Nonempty J] (r : J → Y) :
    D (⨅ j, T (r j)) = ⨅ j, P (r j) := by
  classical
  let ξ := Measure.sum (fun j => P (r j))
  let : IsFiniteMeasure ξ := finiteMeasure_sum_fintype _
  let f (i : J) := (P (r i)).rnDeriv ξ
  have hf (i : J) : Measurable (f i) := Measure.measurable_rnDeriv _ _
  have hρ (i : J) : ξ.withDensity (f i) = P (r i) :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.le_sum (fun j => P (r j)) i).absolutelyContinuous
  let C (i : J) := {x | ∀ j, f i x ≤ f j x}
  have hC (i : J) : MeasurableSet (C i) := by
    have he : C i = ⋂ j, {x | f i x ≤ f j x} := by ext x; simp [C]
    rw [he]
    exact MeasurableSet.iInter (fun j => measurableSet_le (hf i) (hf j))
  have hCover : (⋃ i, C i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => f j x) Finset.univ_nonempty
    exact mem_iUnion.mpr ⟨i,fun j => hi j (Finset.mem_univ _)⟩
  have hloc (i j : J) : (P (r i)).restrict (C i) ≤ (P (r j)).restrict (C i) := by
    rw [← hρ i, ← hρ j, restrict_withDensity (hC i), restrict_withDensity (hC i)]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := ξ) (hC i)] with x hx
    exact hx j
  let u := ⨅ j, T (r j)
  let v := ⨅ j, P (r j)
  have huv : D u ≤ v := le_iInf (fun j =>
    (originalDecoder_mono hD (iInf_le _ j)).trans_eq (hD.recover (r j)))
  let : IsFiniteMeasure (D u) := originalDecoder_isFiniteMeasure hD u
  have hlocImage (i : J) : recoveredBandProjection (eventBandReadoutFamily b P T (C i)) (T (r i)) ≤ u :=
    le_iInf (fun j => originalDecoder_local_pair_order hD hT hMass (r i) (r j) (hC i) (hloc i j))
  have hread (i : J) : v (C i) ≤ D u (C i) := calc
    _ ≤ P (r i) (C i) := (iInf_le (fun j => P (r j)) i) _
    _ = ((P (r i)).restrict (C i)) (C i) := by rw [Measure.restrict_apply (hC i), inter_self]
    _ = D (recoveredBandProjection (eventBandReadoutFamily b P T (C i)) (T (r i))) (C i) :=
      congrArg (fun q : Measure X => q (C i))
        ((hD.restrict (T (r i)) (hC i)).trans
          (congrArg (fun q : Measure X => q.restrict (C i)) (hD.recover (r i)))).symm
    _ ≤ _ := originalDecoder_mono hD (hlocImage i) _
  have hnull (i : J) : (v - D u) (C i) = 0 := by
    rw [Measure.sub_apply (hC i) huv]
    exact tsub_eq_zero_of_le (hread i)
  have hz : v - D u = 0 := Measure.measure_univ_eq_zero.mp
    (by rw [← hCover]; exact measure_iUnion_null hnull)
  have hh := Measure.sub_add_cancel_of_le huv
  rw [hz, zero_add] at hh
  exact hh

#print axioms originalDecoder_finite_meet
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

theorem finite_measure_add_le_cancel_right {a b c : Measure X} [IsFiniteMeasure c]
    (h : a + c ≤ b + c) : a ≤ b := by
  intro E
  have hE := h E
  rw [Measure.add_apply, Measure.add_apply] at hE
  exact (ENNReal.add_le_add_iff_right (measure_ne_top c E)).mp hE

theorem finite_measure_common_inf_of_singular (ν a b : Measure X) [IsFiniteMeasure ν]
    (hd : a ⟂ₘ b) : (ν + a) ⊓ (ν + b) = ν := by
  let w := (ν + a) ⊓ (ν + b)
  have hle : ν ≤ w := le_inf (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl)
  have hsplit : w - ν + ν = w := Measure.sub_add_cancel_of_le hle
  have h1 : w - ν ≤ a := finite_measure_add_le_cancel_right
    (hsplit.trans_le ((inf_le_left : w ≤ ν + a).trans_eq (add_comm ν a)))
  have h2 : w - ν ≤ b := finite_measure_add_le_cancel_right
    (hsplit.trans_le ((inf_le_right : w ≤ ν + b).trans_eq (add_comm ν b)))
  have hz : w - ν = 0 := le_antisymm
    ((le_inf h1 h2).trans_eq (Measure.mutuallySingular_iff_disjoint.mp hd).eq_bot) bot_le
  rw [hz, zero_add] at hsplit
  exact hsplit.symm

/-- The printed full fixed-marginal family, not only one-law AC saturation. -/
def GeneratedCompleteLiftFamily (P : Y → Measure X) (p : X → B) (m : Measure B) : Prop :=
  ∀ (η : Measure X) [IsFiniteMeasure η], CountablyGeneratedAC P η → η.map p = m →
    ∃ y : Y, P y = η

theorem GeneratedCompleteLiftFamily.acComplete {P : Y → Measure X} [∀ y, IsFiniteMeasure (P y)]
    {p : X → B} (hp : Measurable p) {m : Measure B} [IsFiniteMeasure m]
    (hF : GeneratedCompleteLiftFamily P p m) : ACCompleteLiftFamily P p m := by
  intro y η hη hmap
  let : IsFiniteMeasure η := ⟨by
    have hv : (η.map p) univ < ⊤ := by rw [hmap]; exact measure_lt_top _ _
    simpa only [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ] using hv⟩
  exact hF η ((CountablyGeneratedAC.generator P y).trans_ac hη) hmap

theorem measure_solidHull_finite {p : X → B} (hp : Measurable p)
    {m : Measure B} [IsFiniteMeasure m] {ν : Measure X} (h : ν.map p ≤ m) : IsFiniteMeasure ν := by
  refine ⟨?_⟩
  have h' := (h univ).trans_lt (measure_lt_top m univ)
  rwa [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ] at h'

/-- The exact two-fill formula for the printed solid hull. -/
theorem sourceHull_is_two_lift_meet (P : Y → Measure X) [∀ y, IsFiniteMeasure (P y)]
    {p : X → B} (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
    (hm : ∀ y, (P y).map p = m) (hFull : GeneratedCompleteLiftFamily P p m)
    (hs : SingularRowsOnCuts (measurablePullbackBase hp) P)
    (ν : Measure X) (hν : CountablyGeneratedAC P ν) (hle : ν.map p ≤ m) :
    ∃ y z, P y ⊓ P z = ν := by
  let : IsFiniteMeasure ν := measure_solidHull_finite hp hle
  let d := m - ν.map p
  let f := d.rnDeriv m
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hD : m.withDensity f = d :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le Measure.sub_le)
  let α (y : Y) := (P y).withDensity (f ∘ p)
  have hαMap (y : Y) : (α y).map p = d := by
    change ((P y).withDensity (f ∘ p)).map p = d
    rw [map_withDensity_pullback _ hp hf, hm y, hD]
  have haMarg (y : Y) : (ν + α y).map p = m := by
    rw [Measure.map_add _ _ hp, hαMap, add_comm]
    exact Measure.sub_add_cancel_of_le hle
  have hfinite (y : Y) : IsFiniteMeasure (ν + α y) := measure_solidHull_finite hp (haMarg y).le
  have hα (y : Y) : CountablyGeneratedAC P (α y) :=
    (CountablyGeneratedAC.generator P y).trans_ac (withDensity_absolutelyContinuous _ _)
  obtain ⟨e,f,hef⟩ := hs univ (@MeasurableSet.univ X (measurablePullbackBase hp).sigma)
  have hef' : P e ⟂ₘ P f := by simpa only [Measure.restrict_univ] using hef
  let : IsFiniteMeasure (ν + α e) := hfinite e
  let : IsFiniteMeasure (ν + α f) := hfinite f
  obtain ⟨y,hy⟩ := hFull (ν + α e) (hν.add (hα e)) (haMarg e)
  obtain ⟨z,hz⟩ := hFull (ν + α f) (hν.add (hα f)) (haMarg f)
  refine ⟨y,z,?_⟩
  rw [hy,hz]
  exact finite_measure_common_inf_of_singular ν (α e) (α f)
    (hef'.mono_ac (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _))

#print axioms sourceHull_is_two_lift_meet
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

def triangleRows (a b c : Y) : Option Bool → Y
  | none => a
  | some false => b
  | some true => c

theorem iInf_triangleRows {L : Type*} [CompleteLattice L] (g : Y → L) (a b c : Y) :
    (⨅ i, g (triangleRows a b c i)) = g a ⊓ g b ⊓ g c := by
  apply le_antisymm
  · exact le_inf (le_inf (iInf_le _ none) (iInf_le _ (some false))) (iInf_le _ (some true))
  · apply le_iInf
    intro i
    rcases i with _ | (_ | _)
    · exact inf_le_left.trans inf_le_left
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_right

def fourRows (a b c d : Y) : Sum Bool Bool → Y
  | .inl false => a
  | .inl true => b
  | .inr false => c
  | .inr true => d

theorem iInf_fourRows {L : Type*} [CompleteLattice L] (g : Y → L) (a b c d : Y) :
    (⨅ i, g (fourRows a b c d i)) = (g a ⊓ g b) ⊓ (g c ⊓ g d) := by
  apply le_antisymm
  · exact le_inf (le_inf (iInf_le (fun i => g (fourRows a b c d i)) (Sum.inl false)) (iInf_le (fun i => g (fourRows a b c d i)) (Sum.inl true)))
      (le_inf (iInf_le (fun i => g (fourRows a b c d i)) (Sum.inr false)) (iInf_le (fun i => g (fourRows a b c d i)) (Sum.inr true)))
  · apply le_iInf
    intro i
    rcases i with (_ | _) | (_ | _)
    · exact inf_le_left.trans inf_le_left
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_right.trans inf_le_left
    · exact inf_le_right.trans inf_le_right

variable {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X}
variable (hD : OriginalEventDecoderSpec b P T D)
variable (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
variable (hMass : ∀ y, T y univ = P y univ)

noncomputable def nonlinearHullMap (P : Y → Measure X) (T : Y → Measure Ω) (ν : Measure X) : Measure Ω :=
  sInf {η | ∃ y, ν ≤ P y ∧ η = T y}

omit [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] in
theorem nonlinearHullMap_le (ν : Measure X) (y : Y) (h : ν ≤ P y) : nonlinearHullMap P T ν ≤ T y :=
  sInf_le ⟨y,h,rfl⟩

omit [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] in
theorem nonlinearHullMap_mono {ν η : Measure X} (h : ν ≤ η) : nonlinearHullMap P T ν ≤ nonlinearHullMap P T η := by
  apply le_sInf
  intro σ hσ
  obtain ⟨y,hy,he⟩ := hσ
  exact (nonlinearHullMap_le ν y (h.trans hy)).trans_eq he.symm

include hD hT hMass in
theorem nonlinearHullMap_two_meets (a b : Y) :
    nonlinearHullMap P T (P a ⊓ P b) = T a ⊓ T b := by
  apply le_antisymm (le_inf (nonlinearHullMap_le _ a inf_le_left) (nonlinearHullMap_le _ b inf_le_right))
  apply le_sInf
  intro σ hσ
  obtain ⟨c,hc,hσ⟩ := hσ
  rw [hσ]
  let u := T a ⊓ T b
  let w := u ⊓ T c
  have hw : D w = P a ⊓ P b := by
    have h := originalDecoder_finite_meet hD hT hMass (triangleRows a b c)
    have hcon (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : μ = ν) :
        D μ = D ν := finiteDecoder_congr (D := D) _ _ e
    rw [hcon _ _ (iInf_triangleRows T a b c), iInf_triangleRows P a b c, inf_eq_left.mpr hc] at h
    exact h
  have hu : D u = P a ⊓ P b := originalDecoder_meet_pair hD hT hMass a b
  have hwm := hD.imageMass w ((CountablyGeneratedAC.generator T a).mono (inf_le_left.trans inf_le_left))
  have hum := hD.imageMass u ((CountablyGeneratedAC.generator T a).mono inf_le_left)
  have he : w = u := Measure.eq_of_le_of_measure_univ_eq inf_le_left
    (hwm.symm.trans ((congrArg (fun σ : Measure X => σ univ) (hw.trans hu.symm)).trans hum))
  change u ≤ T c
  exact he ▸ (inf_le_right : w ≤ T c)

omit [∀ y, IsFiniteMeasure (P y)] in
theorem nonlinearHullMap_finite (ν : Measure X) (h : ∃ y z, P y ⊓ P z = ν) :
    IsFiniteMeasure (nonlinearHullMap P T ν) := by
  obtain ⟨y,z,hyz⟩ := h
  exact isFiniteMeasure_of_le (T y) (nonlinearHullMap_le ν y (hyz ▸ inf_le_left))

include hD hT hMass in
theorem nonlinearHullMap_recovers (ν : Measure X) (h : ∃ y z, P y ⊓ P z = ν) :
    letI := nonlinearHullMap_finite (T := T) ν h
    D (nonlinearHullMap P T ν) = ν := by
  let := nonlinearHullMap_finite (T := T) ν h
  obtain ⟨a,c,ha⟩ := h
  have he : nonlinearHullMap P T ν = T a ⊓ T c :=
    ha ▸ nonlinearHullMap_two_meets hD hT hMass a c
  exact (finiteDecoder_congr (D := D) _ _ he).trans
    ((originalDecoder_meet_pair hD hT hMass a c).trans ha)

omit [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] in
theorem nonlinearHullMap_mem (ν : Measure X) (h : ∃ y z, P y ⊓ P z = ν) :
    CountablyGeneratedAC T (nonlinearHullMap P T ν) := by
  obtain ⟨y,z,hyz⟩ := h
  exact (CountablyGeneratedAC.generator T y).mono (nonlinearHullMap_le ν y (hyz ▸ inf_le_left))

include hD hT hMass in
theorem nonlinearHullMap_mass (ν : Measure X) (h : ∃ y z, P y ⊓ P z = ν) :
    nonlinearHullMap P T ν univ = ν univ := by
  let := nonlinearHullMap_finite (T := T) ν h
  exact (hD.imageMass _ (nonlinearHullMap_mem (T := T) ν h)).symm.trans
    (congrArg (fun σ : Measure X => σ univ) (nonlinearHullMap_recovers hD hT hMass ν h))

include hD hT hMass in
theorem nonlinearHullMap_meet (ν η : Measure X)
    (hν : ∃ y z, P y ⊓ P z = ν) (hη : ∃ y z, P y ⊓ P z = η)
    (hνη : ∃ y z, P y ⊓ P z = ν ⊓ η) :
    nonlinearHullMap P T (ν ⊓ η) = nonlinearHullMap P T ν ⊓ nonlinearHullMap P T η := by
  obtain ⟨a,c,ha⟩ := hν
  obtain ⟨d,e,hd⟩ := hη
  have ha' : nonlinearHullMap P T ν = T a ⊓ T c :=
    ha ▸ nonlinearHullMap_two_meets hD hT hMass a c
  have hd' : nonlinearHullMap P T η = T d ⊓ T e :=
    hd ▸ nonlinearHullMap_two_meets hD hT hMass d e
  let u := (T a ⊓ T c) ⊓ (T d ⊓ T e)
  have hDec : D u = ν ⊓ η := by
    have h := originalDecoder_finite_meet hD hT hMass (fourRows a c d e)
    rw [finiteDecoder_congr (D := D) _ _ (iInf_fourRows T a c d e),
      iInf_fourRows P a c d e, ha, hd] at h
    exact h
  let := nonlinearHullMap_finite (T := T) (ν ⊓ η) hνη
  have hle : nonlinearHullMap P T (ν ⊓ η) ≤ u := by
    change _ ≤ (T a ⊓ T c) ⊓ (T d ⊓ T e)
    rw [← ha', ← hd']
    exact le_inf (nonlinearHullMap_mono inf_le_left) (nonlinearHullMap_mono inf_le_right)
  have hmu := hD.imageMass u ((CountablyGeneratedAC.generator T a).mono
    (inf_le_left.trans inf_le_left))
  rw [ha',hd']
  exact Measure.eq_of_le_of_measure_univ_eq hle
    ((nonlinearHullMap_mass hD hT hMass _ hνη).trans
      ((congrArg (fun σ : Measure X => σ univ) hDec).symm.trans hmu))

include hD hT hMass in
theorem nonlinearHullMap_partial (y : Y) {A : Set X} (hA : MeasurableSet[b.sigma] A)
    (hBase : recoveredBandProjection (eventBandReadoutFamily b P T A) (T y) = partialHostRow P T A y)
    (h : ∃ y' z, P y' ⊓ P z = (P y).restrict A) :
    nonlinearHullMap P T ((P y).restrict A) = partialHostRow P T A y := by
  have hA' : MeasurableSet A := b.below A hA
  let u := recoveredBandProjection (eventBandReadoutFamily b P T A) (T y)
  have hle : u ≤ nonlinearHullMap P T ((P y).restrict A) := by
    apply le_sInf
    intro σ hσ
    obtain ⟨z,hz,hσ⟩ := hσ
    rw [hσ]
    exact originalDecoder_local_pair_order hD hT hMass y z hA'
      (by have hr := Measure.restrict_mono_measure hz A
          rwa [Measure.restrict_restrict hA', inter_self] at hr)
  have hu : u ≤ T y := sSup_le (fun _ h => h.1)
  have hm := hD.imageMass u ((CountablyGeneratedAC.generator T y).mono hu)
  have hd : D u = (P y).restrict A := (hD.restrict (T y) hA').trans
    (congrArg (fun σ : Measure X => σ.restrict A) (hD.recover y))
  have he := Measure.eq_of_le_of_measure_univ_eq hle
    (hm.symm.trans ((congrArg (fun σ : Measure X => σ univ) hd).trans
      (nonlinearHullMap_mass hD hT hMass _ h).symm))
  exact he.symm.trans hBase

#print axioms nonlinearHullMap_two_meets
#print axioms nonlinearHullMap_meet
#print axioms nonlinearHullMap_partial
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
set_option maxHeartbeats 120000

theorem finite_measure_meet_residuals_singular (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : μ - (μ ⊓ ν) ⟂ₘ ν - (μ ⊓ ν) := by
  let u := μ ⊓ ν
  let w := (μ - u) ⊓ (ν - u)
  have hl : w + u ≤ μ := (add_le_add (inf_le_left : w ≤ μ - u) (le_rfl : u ≤ u)).trans_eq
    (Measure.sub_add_cancel_of_le (show u ≤ μ from inf_le_left))
  have hr : w + u ≤ ν := (add_le_add (inf_le_right : w ≤ ν - u) (le_rfl : u ≤ u)).trans_eq
    (Measure.sub_add_cancel_of_le (show u ≤ ν from inf_le_right))
  have hh : w + u ≤ 0 + u := (le_inf hl hr).trans_eq (zero_add _).symm
  exact Measure.mutuallySingular_iff_disjoint.mpr
    (disjoint_iff.mpr (le_antisymm (finite_measure_add_le_cancel_right hh) bot_le))

theorem sum_le_of_measure_singular {μ ν a : Measure X}
    (hs : μ ⟂ₘ ν) (hμ : μ ≤ a) (hν : ν ≤ a) : μ + ν ≤ a := by
  obtain ⟨C,hC,hμC,hνC⟩ := hs
  have hr : μ.restrict Cᶜ = μ := by
    have h := Measure.restrict_add_restrict_compl (μ := μ) hC
    rwa [Measure.restrict_eq_zero.mpr hμC, zero_add] at h
  have hl : ν.restrict C = ν := by
    have h := Measure.restrict_add_restrict_compl (μ := ν) hC
    rwa [Measure.restrict_eq_zero.mpr hνC, add_zero] at h
  calc
    _ = μ.restrict Cᶜ + ν.restrict C := congrArg₂ (· + ·) hr.symm hl.symm
    _ ≤ a.restrict Cᶜ + a.restrict C := add_le_add
      (Measure.restrict_mono_measure hμ _) (Measure.restrict_mono_measure hν _)
    _ = _ := by rw [add_comm, Measure.restrict_add_restrict_compl hC]

theorem finite_measure_join_residual (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ ⊔ ν = (μ - (μ ⊓ ν)) + (ν - (μ ⊓ ν)) + (μ ⊓ ν) := by
  let u := μ ⊓ ν
  let a := μ - u
  let b := ν - u
  have ha : a + u = μ := Measure.sub_add_cancel_of_le (show u ≤ μ from inf_le_left)
  have hb : b + u = ν := Measure.sub_add_cancel_of_le (show u ≤ ν from inf_le_right)
  apply le_antisymm
  · apply sup_le
    · change μ ≤ a + b + u
      exact ha.symm.trans_le (add_le_add (Measure.le_add_right le_rfl) (le_rfl : u ≤ u))
    · change ν ≤ a + b + u
      exact hb.symm.trans_le (add_le_add (Measure.le_add_left le_rfl) (le_rfl : u ≤ u))
  · have hu : u ≤ μ ⊔ ν := inf_le_left.trans le_sup_left
    have he : (μ ⊔ ν) - u + u = μ ⊔ ν := Measure.sub_add_cancel_of_le hu
    have hl : a ≤ (μ ⊔ ν) - u := finite_measure_add_le_cancel_right (ha.trans_le (le_sup_left.trans_eq he.symm))
    have hr : b ≤ (μ ⊔ ν) - u := finite_measure_add_le_cancel_right (hb.trans_le (le_sup_right.trans_eq he.symm))
    exact (add_le_add (sum_le_of_measure_singular (finite_measure_meet_residuals_singular μ ν) hl hr) (le_rfl : u ≤ u)).trans_eq he

theorem finite_measure_join_add_meet (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ ⊔ ν) + (μ ⊓ ν) = μ + ν := by
  let u := μ ⊓ ν
  let a := μ - u
  let b := ν - u
  have ha : a + u = μ := Measure.sub_add_cancel_of_le (show u ≤ μ from inf_le_left)
  have hb : b + u = ν := Measure.sub_add_cancel_of_le (show u ≤ ν from inf_le_right)
  calc
    _ = ((a + b) + u) + u := congrArg (fun w : Measure X => w + u) (finite_measure_join_residual μ ν)
    _ = (a + u) + (b + u) := by ac_rfl
    _ = _ := congrArg₂ (· + ·) ha hb

theorem finite_signed_diff_TV_add_meet (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation univ + ((μ ⊓ ν) univ + (μ ⊓ ν) univ) =
      μ univ + ν univ := by
  let u := μ ⊓ ν
  let a := μ - u
  let b := ν - u
  have ha : a + u = μ := Measure.sub_add_cancel_of_le (show u ≤ μ from inf_le_left)
  have hb : b + u = ν := Measure.sub_add_cancel_of_le (show u ≤ ν from inf_le_right)
  let J : JordanDecomposition X := ⟨a,b,finite_measure_meet_residuals_singular μ ν⟩
  have he : (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition = J := by
    apply SignedMeasure.toJordanDecomposition_eq
    change _ = a.toSignedMeasure - b.toSignedMeasure
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [← finite_signed_conversion_congr ha, ← finite_signed_conversion_congr hb,
      Measure.toSignedMeasure_add _ _, Measure.toSignedMeasure_add _ _]
    ac_rfl
  change ((μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart +
      (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart) univ +
      (u univ + u univ) = _
  rw [he]
  change (a + b) univ + (u univ + u univ) = _
  rw [Measure.add_apply, ← ha, ← hb, Measure.add_apply, Measure.add_apply]
  ac_rfl

variable {b : BaseSigma X} {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X}
variable (hD : OriginalEventDecoderSpec b P T D)
variable (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
variable (hMass : ∀ y, T y univ = P y univ)

include hD hT hMass in
theorem nonlinearHullMap_join (ν η : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hν : ∃ y z, P y ⊓ P z = ν) (hη : ∃ y z, P y ⊓ P z = η)
    (hνη : ∃ y z, P y ⊓ P z = ν ⊓ η) (hjoin : ∃ y z, P y ⊓ P z = ν ⊔ η) :
    nonlinearHullMap P T (ν ⊔ η) = nonlinearHullMap P T ν ⊔ nonlinearHullMap P T η := by
  let : IsFiniteMeasure (nonlinearHullMap P T ν) := nonlinearHullMap_finite _ hν
  let : IsFiniteMeasure (nonlinearHullMap P T η) := nonlinearHullMap_finite _ hη
  have hle : nonlinearHullMap P T ν ⊔ nonlinearHullMap P T η ≤ nonlinearHullMap P T (ν ⊔ η) :=
    sup_le (nonlinearHullMap_mono le_sup_left) (nonlinearHullMap_mono le_sup_right)
  let : IsFiniteMeasure (nonlinearHullMap P T (ν ⊔ η)) := nonlinearHullMap_finite _ hjoin
  let : IsFiniteMeasure (nonlinearHullMap P T ν ⊔ nonlinearHullMap P T η) :=
    isFiniteMeasure_of_le (nonlinearHullMap P T (ν ⊔ η)) hle
  have heHost := congrArg (fun σ : Measure Ω => σ univ)
    (finite_measure_join_add_meet (nonlinearHullMap P T ν) (nonlinearHullMap P T η))
  have heSrc := congrArg (fun σ : Measure X => σ univ) (finite_measure_join_add_meet ν η)
  simp only [Measure.add_apply] at heHost heSrc
  rw [← nonlinearHullMap_meet hD hT hMass _ _ hν hη hνη,
    nonlinearHullMap_mass hD hT hMass _ hν, nonlinearHullMap_mass hD hT hMass _ hη] at heHost
  have hz := heHost.trans heSrc.symm
  rw [nonlinearHullMap_mass hD hT hMass _ hνη, ← nonlinearHullMap_mass hD hT hMass _ hjoin] at hz
  apply Eq.symm
  apply Measure.eq_of_le_of_measure_univ_eq hle
  exact (ENNReal.add_left_inj (measure_ne_top (ν ⊓ η) univ)).mp hz

include hD hT hMass in
theorem nonlinearHullMap_TVDistance (ν η : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hν : ∃ y z, P y ⊓ P z = ν) (hη : ∃ y z, P y ⊓ P z = η)
    (hνη : ∃ y z, P y ⊓ P z = ν ⊓ η) :
    letI := nonlinearHullMap_finite (T := T) _ hν
    letI := nonlinearHullMap_finite (T := T) _ hη
    ((nonlinearHullMap P T ν).toSignedMeasure - (nonlinearHullMap P T η).toSignedMeasure).totalVariation univ =
      (ν.toSignedMeasure - η.toSignedMeasure).totalVariation univ := by
  let := nonlinearHullMap_finite (T := T) _ hν
  let := nonlinearHullMap_finite (T := T) _ hη
  have hh := finite_signed_diff_TV_add_meet (nonlinearHullMap P T ν) (nonlinearHullMap P T η)
  rw [← nonlinearHullMap_meet hD hT hMass _ _ hν hη hνη,
    nonlinearHullMap_mass hD hT hMass _ hν, nonlinearHullMap_mass hD hT hMass _ hη,
    nonlinearHullMap_mass hD hT hMass _ hνη] at hh
  exact (ENNReal.add_left_inj (ENNReal.add_ne_top.mpr ⟨measure_ne_top (ν ⊓ η) univ,measure_ne_top (ν ⊓ η) univ⟩)).mp
    (hh.trans (finite_signed_diff_TV_add_meet ν η).symm)

#print axioms nonlinearHullMap_TVDistance
#print axioms nonlinearHullMap_join
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

/-- The book's density bound mν≤1 as domination of the base marginal. -/
def InMeasureSolidHull (P : Y → Measure X) (p : X → B) (m : Measure B) (ν : Measure X) : Prop :=
  CountablyGeneratedAC P ν ∧ ν.map p ≤ m

theorem InMeasureSolidHull.downward {P : Y → Measure X} {p : X → B} (hp : Measurable p)
    {m : Measure B} {ν η : Measure X} (h : InMeasureSolidHull P p m η) (hle : ν ≤ η) :
    InMeasureSolidHull P p m ν := ⟨h.1.mono hle,(Measure.map_mono hle hp).trans h.2⟩

structure NonlinearMeasureSolidExtensionSpec (P : Y → Measure X) (p : X → B) (hp : Measurable p)
    (m : Measure B) (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    (D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X)
    (SD : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P)
    (E : Measure X → Measure Ω) : Prop where
  finite : ∀ ν, InMeasureSolidHull P p m ν → IsFiniteMeasure (E ν)
  image : ∀ ν, InMeasureSolidHull P p m ν → CountablyGeneratedAC T (E ν)
  recover : ∀ ν (hν : InMeasureSolidHull P p m ν), @D (E ν) (finite ν hν) = ν
  row : ∀ y, E (P y) = T y
  partialRow : ∀ y {A : Set X}, MeasurableSet[(measurablePullbackBase hp).sigma] A →
    E ((P y).restrict A) = recoveredBandProjection (cutChanges P T A) (T y)
  twoMeet : ∀ y z, E (P y ⊓ P z) = T y ⊓ T z
  countFiniteMeet : ∀ (n : ℕ) (r : Fin (n + 1) → Y), E (⨅ i, P (r i)) = ⨅ i, T (r i)
  mass : ∀ ν, InMeasureSolidHull P p m ν → E ν univ = ν univ
  inf : ∀ μ ν, InMeasureSolidHull P p m μ → InMeasureSolidHull P p m ν → E (μ ⊓ ν) = E μ ⊓ E ν
  sup : ∀ μ ν, InMeasureSolidHull P p m μ → InMeasureSolidHull P p m ν →
    InMeasureSolidHull P p m (μ ⊔ ν) → E (μ ⊔ ν) = E μ ⊔ E ν
  distance : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : InMeasureSolidHull P p m μ) (hν : InMeasureSolidHull P p m ν),
    letI := finite μ hμ
    letI := finite ν hν
    ((E μ).toSignedMeasure - (E ν).toSignedMeasure).totalVariation univ =
      (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation univ
  signedDifference : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : InMeasureSolidHull P p m μ) (hν : InMeasureSolidHull P p m ν),
    letI := finite μ hμ
    letI := finite ν hν
    (SD ⟨(E μ).toSignedMeasure - (E ν).toSignedMeasure,
      signed_diff_mem T (E μ) (E ν) (image μ hμ) (image ν hν)⟩).1 =
      μ.toSignedMeasure - ν.toSignedMeasure
  uniqueByTwoMeets : ∀ (E' : Measure X → Measure Ω),
    (∀ y z, E' (P y ⊓ P z) = T y ⊓ T z) → ∀ ν, InMeasureSolidHull P p m ν → E' ν = E ν

/-- The literal branching nonlinear extension, with uniqueness only
under the finite-meet prescription, not among arbitrary isometries. -/
theorem original_nonlinear_solid_extension_of_branching_isometry (P : Y → Measure X)
    [∀ y, IsFiniteMeasure (P y)] {p : X → B} (hp : Measurable p) (m : Measure B)
    [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m) (hFull : GeneratedCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hs : SingularRowsOnCuts (measurablePullbackBase hp) P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hMass : ∀ y, T y univ = P y univ) :
    ∃ (D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X)
      (SD : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P) (E : Measure X → Measure Ω),
      OriginalEventDecoderSpec (measurablePullbackBase hp) P T D ∧
      NonlinearMeasureSolidExtensionSpec P p hp m T D SD E := by

  let hFill := hFull.acComplete hp
  obtain ⟨D,I,hD,hPositive,SD,SI,hSigned⟩ :=
    original_signed_section_of_branching_isometry P hp m hm hFill hF hs T hT hMass
      ∅ (by simp) (by simp)
  let E := nonlinearHullMap P T
  have hPair (ν : Measure X) (hν : InMeasureSolidHull P p m ν) : ∃ y z, P y ⊓ P z = ν :=
    sourceHull_is_two_lift_meet P hp m hm hFull hs ν hν.1 hν.2
  have hrow (y : Y) : InMeasureSolidHull P p m (P y) :=
    ⟨CountablyGeneratedAC.generator P y, (hm y).le⟩
  refine ⟨D,SD,E,hD,⟨?_,?_,?_,?_,?_,nonlinearHullMap_two_meets hD hT hMass,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro ν hν
    exact nonlinearHullMap_finite _ (hPair ν hν)
  · intro ν hν
    exact nonlinearHullMap_mem _ (hPair ν hν)
  · intro ν hν
    exact nonlinearHullMap_recovers hD hT hMass _ (hPair ν hν)
  · intro y
    simpa only [inf_idem] using nonlinearHullMap_two_meets hD hT hMass y y
  · intro y A hA
    let b := measurablePullbackBase hp
    have hcan : eventBandReadoutFamily b P T A = eventBandGenerators b P T A :=
      funext (fun r => recoveredBandProjection_eq (cutChanges P T r.patch) (T r.row))
    have hBase : recoveredBandProjection (eventBandReadoutFamily b P T A) (T y) = partialHostRow P T A y := by
      rw [hcan, recoveredBandProjection_eq]
      exact originalEventBand_eq_baseCut hF (complementaryCutSingular_of_isometry hF T hT) hT
        (cutMassReadout_of_branching_isometry hF T hT hMass (measurablePullbackBase_common_marginal hp m hm) hs)
        hMass (eventOverlapWitness_of_ACCompleteLiftFamily P hp m hm hFill) hA (T y)
    exact (nonlinearHullMap_partial hD hT hMass y hA hBase
      (hPair _ ((hrow y).downward hp Measure.restrict_le_self))).trans
        (recoveredBandProjection_eq (cutChanges P T A) (T y)).symm
  · intro n r
    let ξ := ⨅ j, P (r j)
    let u := ⨅ j, T (r j)
    have hξ : InMeasureSolidHull P p m ξ := (hrow (r 0)).downward hp (iInf_le _ 0)
    have hle : E ξ ≤ u := le_iInf (fun i => nonlinearHullMap_le ξ (r i) (iInf_le _ i))
    let : IsFiniteMeasure (E ξ) := nonlinearHullMap_finite _ (hPair _ hξ)
    have hmu := hD.imageMass u ((CountablyGeneratedAC.generator T (r 0)).mono (iInf_le _ 0))
    have hdec : D u = ξ := originalDecoder_finite_meet hD hT hMass r
    exact Measure.eq_of_le_of_measure_univ_eq hle ((nonlinearHullMap_mass hD hT hMass _ (hPair _ hξ)).trans
      ((congrArg (fun σ : Measure X => σ univ) hdec).symm.trans hmu))
  · intro ν hν
    exact nonlinearHullMap_mass hD hT hMass _ (hPair ν hν)
  · intro μ ν hμ hν
    exact nonlinearHullMap_meet hD hT hMass μ ν (hPair μ hμ) (hPair ν hν)
      (hPair _ (hμ.downward hp inf_le_left))
  · intro μ ν hμ hν hJoin
    let := measure_solidHull_finite hp hμ.2
    let := measure_solidHull_finite hp hν.2
    exact nonlinearHullMap_join hD hT hMass μ ν (hPair μ hμ) (hPair ν hν)
      (hPair _ (hμ.downward hp inf_le_left)) (hPair _ hJoin)
  · intro μ ν _ _ hμ hν
    exact nonlinearHullMap_TVDistance hD hT hMass μ ν (hPair μ hμ) (hPair ν hν)
      (hPair _ (hμ.downward hp inf_le_left))
  · intro μ ν _ _ hμ hν
    let : IsFiniteMeasure (E μ) := nonlinearHullMap_finite _ (hPair μ hμ)
    let : IsFiniteMeasure (E ν) := nonlinearHullMap_finite _ (hPair ν hν)
    let : IsFiniteMeasure (D (E μ)) := originalDecoder_isFiniteMeasure hD _
    let : IsFiniteMeasure (D (E ν)) := originalDecoder_isFiniteMeasure hD _
    let qμ := nonlinearHullMap_mem (T := T) μ (hPair μ hμ)
    let qν := nonlinearHullMap_mem (T := T) ν (hPair ν hν)
    let s : signedGeneratedBand T := ⟨(E μ).toSignedMeasure,signed_toSignedMeasure_mem T _ qμ⟩
    let t : signedGeneratedBand T := ⟨(E ν).toSignedMeasure,signed_toSignedMeasure_mem T _ qν⟩
    change (SD (s - t)).1 = _
    exact (congrArg (fun w : signedGeneratedBand P => w.1) (map_sub SD s t)).trans
      (congrArg₂ (· - ·)
        ((hSigned.decoderPositive _ qμ).trans
          (finite_signed_conversion_congr (nonlinearHullMap_recovers hD hT hMass _ (hPair μ hμ))))
        ((hSigned.decoderPositive _ qν).trans
          (finite_signed_conversion_congr (nonlinearHullMap_recovers hD hT hMass _ (hPair ν hν)))))
  · intro E' hE' ν hν
    obtain ⟨a,c,h⟩ := hPair ν hν
    rw [← h]
    exact (hE' a c).trans (nonlinearHullMap_two_meets hD hT hMass a c).symm

#print axioms original_nonlinear_solid_extension_of_branching_isometry
end InvariantsAndUniversality.MeasureGeometry


open MeasureTheory Set
open scoped ENNReal NNReal
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X B Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
set_option maxHeartbeats 600000

abbrev AvailabilityCrossTest (X Y : Type*) [MeasurableSpace X] :=
  {C : Set X // MeasurableSet C} × Y × Y

noncomputable def availabilityCross (P : Y → Measure X) (p : X → B) (m : Measure B)
    (i : AvailabilityCrossTest X Y) : Set B :=
  partialRowPatch ((P i.2.1).restrict i.1.1) p m ∩
    partialRowPatch ((P i.2.2).restrict i.1.1ᶜ) p m

theorem availabilityCross_measurable (P : Y → Measure X) (p : X → B) (m : Measure B)
    (i : AvailabilityCrossTest X Y) : MeasurableSet (availabilityCross P p m i) :=
  (partialRowPatch_measurable _ _ _).inter (partialRowPatch_measurable _ _ _)

theorem marginal_event_supported_on_patch {v : Measure X} [IsFiniteMeasure v] {p : X → B}
    (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m] (hle : v.map p ≤ m)
    {A : Set B} (hA : MeasurableSet A) (h0 : m (A ∩ partialRowPatch v p m) = 0) :
    v (p ⁻¹' A) = 0 := by
  have hf : clippedBaseDensity v p m =ᵐ[m] (v.map p).rnDeriv m := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hle] with b hb
    exact inf_eq_left.mpr (hb : (v.map p).rnDeriv m b ≤ 1)
  have he : m.withDensity (clippedBaseDensity v p m) = v.map p :=
    (withDensity_congr_ae hf).trans (Measure.withDensity_rnDeriv_eq _ _ hle.absolutelyContinuous)
  have hnull : clippedBaseDensity v p m =ᵐ[m.restrict A] 0 := by
    apply ae_iff.mpr
    have hv : {b | ¬clippedBaseDensity v p m b = (0 : B → ℝ≥0∞) b} = partialRowPatch v p m := by
      ext b
      exact bot_lt_iff_ne_bot.symm
    rw [hv, Measure.restrict_apply (partialRowPatch_measurable _ _ _), inter_comm]
    exact h0
  rw [← Measure.map_apply hp hA, ← he, withDensity_apply _ hA, lintegral_congr_ae hnull]
  simp

theorem one_row_patches_cover_mod_zero (ρ : Measure X) [IsFiniteMeasure ρ] {p : X → B}
    (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m] (hm : ρ.map p = m)
    {C : Set X} (hC : MeasurableSet C) :
    m (partialRowPatch (ρ.restrict C) p m ∪ partialRowPatch (ρ.restrict Cᶜ) p m)ᶜ = 0 := by
  let A := (partialRowPatch (ρ.restrict C) p m ∪ partialRowPatch (ρ.restrict Cᶜ) p m)ᶜ
  have hA : MeasurableSet A := ((partialRowPatch_measurable _ _ _).union (partialRowPatch_measurable _ _ _)).compl
  have h₁ : (ρ.restrict C).map p ≤ m := (Measure.map_mono Measure.restrict_le_self hp).trans_eq hm
  have h₂ : (ρ.restrict Cᶜ).map p ≤ m := (Measure.map_mono Measure.restrict_le_self hp).trans_eq hm
  have he₁ : A ∩ partialRowPatch (ρ.restrict C) p m = ∅ := by
    ext b
    simp only [A, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.notMem_empty, iff_false]
    exact fun h => h.1 (Or.inl h.2)
  have he₂ : A ∩ partialRowPatch (ρ.restrict Cᶜ) p m = ∅ := by
    ext b
    simp only [A, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.notMem_empty, iff_false]
    exact fun h => h.1 (Or.inr h.2)
  have hz₁ := marginal_event_supported_on_patch hp m h₁ hA (by rw [he₁]; exact measure_empty)
  have hz₂ := marginal_event_supported_on_patch hp m h₂ hA (by rw [he₂]; exact measure_empty)
  change m A = 0
  rw [← hm, Measure.map_apply hp hA, ← Measure.restrict_add_restrict_compl (μ := ρ) hC,
    Measure.add_apply, hz₁, hz₂, zero_add]

/-- An event has one base representative under every lift on the forced patch.
The equality is measure-relative, not a global pointwise reconstruction. -/
def UniformForcedTrace (P : Y → Measure X) (p : X → B) (R : Set B) : Prop :=
  ∀ C : Set X, MeasurableSet C → ∃ A : Set B, MeasurableSet A ∧
    ∀ y, C =ᵐ[(P y).restrict (p ⁻¹' R)] (p ⁻¹' A)

theorem forcedTrace_of_no_cross (P : Y → Measure X) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : X → B} (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
    (hm : ∀ y, (P y).map p = m)
    {R : Set B} (hR : MeasurableSet R)
    (hz : ∀ i, m (R ∩ availabilityCross P p m i) = 0) :
    UniformForcedTrace P p R := by
  classical
  intro C hC
  let y₀ : Y := Classical.choice ‹Nonempty Y›
  let A := partialRowPatch ((P y₀).restrict C) p m
  let G := partialRowPatch ((P y₀).restrict Cᶜ) p m
  have hA : MeasurableSet A := partialRowPatch_measurable _ _ _
  have hG : MeasurableSet G := partialRowPatch_measurable _ _ _
  have hcover : m (A ∪ G)ᶜ = 0 := one_row_patches_cover_mod_zero (P y₀) hp m (hm y₀) hC
  refine ⟨A,hA,fun y => ae_eq_set.mpr ⟨?_,?_⟩⟩
  · let W := partialRowPatch ((P y).restrict C) p m
    have hcross : m (R ∩ (W ∩ G)) = 0 := hz (⟨C,hC⟩,y,y₀)
    have h0 : m ((R \ A) ∩ W) = 0 := by
      apply measure_mono_null _ (measure_union_null hcross hcover)
      intro b ⟨⟨hbR,hbA⟩,hbW⟩
      by_cases hbG : b ∈ G
      · exact Or.inl ⟨hbR,hbW,hbG⟩
      · exact Or.inr (fun h => h.elim hbA hbG)
    have hl : ((P y).restrict C).map p ≤ m := (Measure.map_mono Measure.restrict_le_self hp).trans_eq (hm y)
    have hn := marginal_event_supported_on_patch hp m hl (hR.diff hA) h0
    rw [Measure.restrict_apply' (hp hR), Measure.restrict_apply' hC] at *
    have he : (C \ p ⁻¹' A) ∩ (p ⁻¹' R) = p ⁻¹' (R \ A) ∩ C := by ext x; simp; tauto
    rwa [he]
  · let W := partialRowPatch ((P y).restrict Cᶜ) p m
    have hcross : m (R ∩ (A ∩ W)) = 0 := hz (⟨C,hC⟩,y₀,y)
    have h0 : m ((R ∩ A) ∩ W) = 0 := by simpa only [inter_assoc] using hcross
    have hl : ((P y).restrict Cᶜ).map p ≤ m := (Measure.map_mono Measure.restrict_le_self hp).trans_eq (hm y)
    have hn := marginal_event_supported_on_patch hp m hl (hR.inter hA) h0
    rw [Measure.restrict_apply' (hp hR), Measure.restrict_apply' hC.compl] at *
    have he : (p ⁻¹' A \ C) ∩ (p ⁻¹' R) = p ⁻¹' (R ∩ A) ∩ Cᶜ := by ext x; simp; tauto
    rwa [he]

#print axioms forcedTrace_of_no_cross
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X B Y : Type*} [MeasurableSpace X] [MeasurableSpace B]
set_option maxHeartbeats 600000

def PartialAvailableRow (P : Y → Measure X) (p : X → B) (m : Measure B)
    (A : Set B) (ρ : Measure X) : Prop := CountablyGeneratedAC P ρ ∧ ρ.map p = m.restrict A

theorem normalized_cell_row_on_subset (P : Y → Measure X) [∀ y, IsFiniteMeasure (P y)]
    {p : X → B} (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
    (hm : ∀ y, (P y).map p = m) (y : Y) {C : Set X} {A : Set B} (hA : MeasurableSet A)
    (hle : A ⊆ partialRowPatch ((P y).restrict C) p m) :
    ∃ ρ : Measure X, PartialAvailableRow P p m A ρ ∧ ρ ≪ (P y).restrict C := by
  let v := (P y).restrict C
  let r := normalizedPartialRow v p m
  let ρ := r.restrict (p ⁻¹' A)
  have hv : v.map p ≤ m := (Measure.map_mono Measure.restrict_le_self hp).trans_eq (hm y)
  have hmap : r.map p = m.restrict (partialRowPatch v p m) := normalizedPartialRow_map hp hv
  have hr : ρ ≪ v := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
    (normalizedPartialRow_absolutelyContinuous v p m)
  refine ⟨ρ,⟨(CountablyGeneratedAC.generator P y).trans_ac
    (hr.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)),?_⟩,hr⟩
  change (r.restrict (p ⁻¹' A)).map p = _
  rw [← Measure.restrict_map hp hA,hmap,Measure.restrict_restrict hA,inter_eq_left.mpr hle]

theorem cross_patch_singular_rows (P : Y → Measure X) [∀ y, IsFiniteMeasure (P y)]
    {p : X → B} (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
    (hm : ∀ y, (P y).map p = m) (i : AvailabilityCrossTest X Y)
    {A : Set B} (hA : MeasurableSet A) (hle : A ⊆ availabilityCross P p m i) :
    ∃ ρ η : Measure X, PartialAvailableRow P p m A ρ ∧ PartialAvailableRow P p m A η ∧ ρ ⟂ₘ η := by
  obtain ⟨ρ,hρ,hρa⟩ := normalized_cell_row_on_subset P hp m hm i.2.1 hA (fun _ hx => (hle hx).1)
  obtain ⟨η,hη,hηa⟩ := normalized_cell_row_on_subset P hp m hm i.2.2 hA (fun _ hx => (hle hx).2)
  have hs : (P i.2.1).restrict i.1.1 ⟂ₘ (P i.2.2).restrict i.1.1ᶜ := by
    refine ⟨i.1.1ᶜ,i.1.2.compl,?_ ,?_⟩
    · rw [Measure.restrict_apply i.1.2.compl, compl_inter_self, measure_empty]
    · rw [compl_compl,Measure.restrict_apply i.1.2,inter_compl_self,measure_empty]
  exact ⟨ρ,η,hρ,hη,hs.mono_ac hρa hηa⟩

theorem disjoint_base_supported_measures {p : X → B} (hp : Measurable p) (m : Measure B)
    {A C : Set B} (hA : MeasurableSet A) (_hC : MeasurableSet C) (hd : Disjoint A C)
    {ρ η : Measure X} (hρ : ρ.map p = m.restrict A) (hη : η.map p = m.restrict C) : ρ ⟂ₘ η := by
  refine ⟨p ⁻¹' Aᶜ,hp hA.compl,?_,?_⟩
  · rw [← Measure.map_apply hp hA.compl,hρ,Measure.restrict_apply hA.compl,compl_inter_self,measure_empty]
  · rw [← preimage_compl,compl_compl,← Measure.map_apply hp hA,hη,Measure.restrict_apply hA,
      disjoint_iff_inter_eq_empty.mp hd,measure_empty]

theorem paste_singular_partial_pairs (P : Y → Measure X) {p : X → B} (hp : Measurable p)
    (m : Measure B) {A : ℕ → Set B} (hA : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Function.onFun Disjoint A))
    (ρ η : ℕ → Measure X) (hρ : ∀ n, PartialAvailableRow P p m (A n) (ρ n))
    (hη : ∀ n, PartialAvailableRow P p m (A n) (η n)) (hs : ∀ n, ρ n ⟂ₘ η n) :
    PartialAvailableRow P p m (⋃ n, A n) (Measure.sum ρ) ∧
      PartialAvailableRow P p m (⋃ n, A n) (Measure.sum η) ∧ Measure.sum ρ ⟂ₘ Measure.sum η := by
  have hmap (α : ℕ → Measure X) (hα : ∀ n, PartialAvailableRow P p m (A n) (α n)) :
      (Measure.sum α).map p = m.restrict (⋃ n, A n) := by
    rw [Measure.map_sum hp.aemeasurable, Measure.restrict_iUnion hd hA]
    exact congrArg Measure.sum (funext fun n => (hα n).2)
  refine ⟨⟨CountablyGeneratedAC.sum (fun n => (hρ n).1), hmap ρ hρ⟩,
    ⟨CountablyGeneratedAC.sum (fun n => (hη n).1), hmap η hη⟩,?_⟩
  apply Measure.MutuallySingular.sum_left.mpr
  intro i
  apply Measure.MutuallySingular.sum_right.mpr
  intro j
  by_cases e : i = j
  · subst j
    exact hs i
  · exact disjoint_base_supported_measures hp m (hA i) (hA j) (hd e) (hρ i).2 (hη j).2

/-- The exact binary-availability rank split: two disjoint rows on the
branching patch, and one uniform event trace on its complement.
The branching patch is an essential, not pointwise, union of tests. -/
theorem availability_rank_one_branch_split (P : Y → Measure X) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : X → B} (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
    (hm : ∀ y, (P y).map p = m) :
    ∃ (J : Set (AvailabilityCrossTest X Y)), J.Countable ∧
      let A := ⋃ j : J, availabilityCross P p m j.1
      MeasurableSet A ∧ (∀ i, m (availabilityCross P p m i \ A) = 0) ∧
      UniformForcedTrace P p Aᶜ ∧
      ∃ ρ η, PartialAvailableRow P p m A ρ ∧ PartialAvailableRow P p m A η ∧ ρ ⟂ₘ η := by
  classical
  let V := availabilityCross P p m
  obtain ⟨J,hJ,hcover⟩ := finiteMeasure_countable_essential_cover m V (availabilityCross_measurable P p m)
  let : Countable J := hJ.to_subtype
  let A := ⋃ j : J, V j.1
  have hA : MeasurableSet A := MeasurableSet.iUnion (fun j => availabilityCross_measurable P p m _)
  have hforced : UniformForcedTrace P p Aᶜ := by
    apply forcedTrace_of_no_cross P hp m hm hA.compl
    intro i
    have he : Aᶜ ∩ V i = V i \ A := by ext x; simp [and_comm]
    exact he.symm ▸ hcover i
  obtain ⟨f,hf⟩ := exists_surjective_nat (Option J)
  let V' (j : Option J) : Set B := match j with | none => ∅ | some i => V i.1
  let E (n : ℕ) := V' (f n)
  let B' (n : ℕ) := disjointed E n
  have hE (n : ℕ) : MeasurableSet (E n) := by
    change MeasurableSet (V' (f n))
    cases f n with
    | none => exact MeasurableSet.empty
    | some i => exact availabilityCross_measurable P p m i.1
  have hB (n : ℕ) : MeasurableSet (B' n) := MeasurableSet.disjointed hE n
  have hBA : (⋃ n, B' n) = A := by
    change (⋃ n, disjointed E n) = _
    rw [iUnion_disjointed]
    change (⋃ n, V' (f n)) = _
    rw [hf.iUnion_comp V']
    ext x
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      cases i with
      | none => exact False.elim hi
      | some j => exact mem_iUnion.mpr ⟨j,hi⟩
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨some j,hj⟩
  have hl (n : ℕ) : ∃ ρ η, PartialAvailableRow P p m (B' n) ρ ∧
      PartialAvailableRow P p m (B' n) η ∧ ρ ⟂ₘ η := by
    have hle : B' n ⊆ E n := disjointed_le E n
    cases h : f n with
    | none =>
      have hz : B' n = ∅ := subset_empty_iff.mp (by simpa only [E, h, V'] using hle)
      rw [hz]
      have hr : PartialAvailableRow P p m ∅ 0 :=
        ⟨CountablyGeneratedAC.zero P, by rw [Measure.map_zero, Measure.restrict_empty]⟩
      exact ⟨0,0,hr,hr,Measure.MutuallySingular.zero_right⟩
    | some j =>
      exact cross_patch_singular_rows P hp m hm j.1 (hB n) (by simpa only [E, h, V'] using hle)
  choose ρ η hρ hη hs using hl
  have hpaste := paste_singular_partial_pairs P hp m hB (disjoint_disjointed E) ρ η hρ hη hs
  rw [hBA] at hpaste
  exact ⟨J,hJ,hA,hcover,hforced,Measure.sum ρ,Measure.sum η,hpaste⟩

#print axioms availability_rank_one_branch_split
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X B Y : Type*} [MeasurableSpace X] [MeasurableSpace B]
set_option maxHeartbeats 600000

theorem UniformForcedTrace.ac_readout {P : Y → Measure X} {p : X → B}
    (hp : Measurable p) {R : Set B} (hR : MeasurableSet R) (h : UniformForcedTrace P p R)
    {C : Set X} (hC : MeasurableSet C) :
    ∃ A : Set B, MeasurableSet A ∧
      ∀ (ν : Measure X), CountablyGeneratedAC P ν →
        C =ᵐ[ν.restrict (p ⁻¹' R)] (p ⁻¹' A) := by
  obtain ⟨A,hA,htrace⟩ := h C hC
  refine ⟨A,hA,?_⟩
  intro ν hν
  obtain ⟨J, hJ, hν⟩ := hν
  let := hJ.to_subtype
  have hac := hν.restrict (p ⁻¹' R)
  rw [Measure.restrict_sum _ (hp hR)] at hac
  refine hac.ae_eq (ae_eq_set.mpr ?_)
  constructor
  · rw [Measure.sum_apply _ (hC.diff (hp hA))]
    have h0 (j : J) := (ae_eq_set.mp (htrace j.1)).1
    simp only [h0, tsum_zero]
  · rw [Measure.sum_apply _ ((hp hA).diff hC)]
    have h0 (j : J) := (ae_eq_set.mp (htrace j.1)).2
    simp only [h0, tsum_zero]

theorem measure_eq_of_uniformForcedTrace {P : Y → Measure X} {p : X → B}
    (hp : Measurable p) {R : Set B} (hR : MeasurableSet R) (h : UniformForcedTrace P p R)
    {ν η : Measure X} (hν : CountablyGeneratedAC P ν) (hη : CountablyGeneratedAC P η)
    (hv : ν.restrict (p ⁻¹' R) = ν) (he : η.restrict (p ⁻¹' R) = η)
    (hmap : ν.map p = η.map p) : ν = η := by
  ext C hC
  obtain ⟨A,hA,hread⟩ := h.ac_readout hp hR hC
  have hν' := hread ν hν
  have hη' := hread η hη
  rw [hv] at hν'
  rw [he] at hη'
  exact (measure_congr hν').trans ((Measure.map_apply hp hA).symm.trans
    ((congrArg (fun σ : Measure B => σ A) hmap).trans
      ((Measure.map_apply hp hA).trans (measure_congr hη').symm)))

theorem forced_part_of_singular_partial_rows_null (P : Y → Measure X) {p : X → B} (hp : Measurable p)
    (m : Measure B) {R A : Set B} (hR : MeasurableSet R) (_hA : MeasurableSet A)
    (h : UniformForcedTrace P p R) {ρ η : Measure X}
    (hρ : PartialAvailableRow P p m A ρ) (hη : PartialAvailableRow P p m A η)
    (hd : ρ ⟂ₘ η) : m (R ∩ A) = 0 := by
  let ρ' := ρ.restrict (p ⁻¹' R)
  let η' := η.restrict (p ⁻¹' R)
  have hρm : ρ'.map p = m.restrict (R ∩ A) := by
    change (ρ.restrict (p ⁻¹' R)).map p = _
    rw [← Measure.restrict_map hp hR,hρ.2,Measure.restrict_restrict hR]
  have hηm : η'.map p = m.restrict (R ∩ A) := by
    change (η.restrict (p ⁻¹' R)).map p = _
    rw [← Measure.restrict_map hp hR,hη.2,Measure.restrict_restrict hR]
  have hρ' : ρ'.restrict (p ⁻¹' R) = ρ' := by
    change (ρ.restrict (p ⁻¹' R)).restrict (p ⁻¹' R) = _
    rw [Measure.restrict_restrict (hp hR),inter_self]
  have hη' : η'.restrict (p ⁻¹' R) = η' := by
    change (η.restrict (p ⁻¹' R)).restrict (p ⁻¹' R) = _
    rw [Measure.restrict_restrict (hp hR),inter_self]
  have he : ρ' = η' := measure_eq_of_uniformForcedTrace hp hR h
    (hρ.1.mono Measure.restrict_le_self) (hη.1.mono Measure.restrict_le_self) hρ' hη' (hρm.trans hηm.symm)
  have hs : ρ' ⟂ₘ η' := hd.mono Measure.restrict_le_self Measure.restrict_le_self
  rw [← he] at hs
  have hz : ρ' = 0 := by
    change ρ' = ⊥
    simpa only [inf_idem] using (Measure.mutuallySingular_iff_disjoint.mp hs).eq_bot
  rw [hz, Measure.map_zero] at hρm
  have hh := congrArg (fun σ : Measure B => σ univ) hρm.symm
  simpa only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using hh

theorem forcedSourceRows_coincide (P : Y → Measure X) {p : X → B} (hp : Measurable p)
    (m : Measure B) (hm : ∀ y, (P y).map p = m)
    {R : Set B} (hR : MeasurableSet R) (h : UniformForcedTrace P p R) (y z : Y) :
    (P y).restrict (p ⁻¹' R) = (P z).restrict (p ⁻¹' R) := by
  apply measure_eq_of_uniformForcedTrace hp hR h
  · exact (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self
  · exact (CountablyGeneratedAC.generator P z).mono Measure.restrict_le_self
  · rw [Measure.restrict_restrict (hp hR),inter_self]
  · rw [Measure.restrict_restrict (hp hR),inter_self]
  · rw [← Measure.restrict_map hp hR, ← Measure.restrict_map hp hR, hm y, hm z]

#print axioms forced_part_of_singular_partial_rows_null
#print axioms forcedSourceRows_coincide
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X B Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
set_option maxHeartbeats 600000

/-- Base linearity on the forced patch: put the marginal density on
the fixed physical row. The host row need not itself have point fibres. -/
noncomputable def baseDensityRow (p : X → B) (m : Measure B) (ρ : Measure X) (ν : Measure B) : Measure X :=
  ρ.withDensity (ν.rnDeriv m ∘ p)

theorem baseDensityRow_AC (p : X → B) (m : Measure B) (ρ : Measure X) (ν : Measure B) :
    baseDensityRow p m ρ ν ≪ ρ := withDensity_absolutelyContinuous _ _

theorem baseDensityRow_map {p : X → B} (hp : Measurable p) {m : Measure B} [IsFiniteMeasure m]
    {ρ : Measure X} (hm : ρ.map p = m) {ν : Measure B} [IsFiniteMeasure ν] (hν : ν ≪ m) :
    (baseDensityRow p m ρ ν).map p = ν := by
  rw [baseDensityRow,map_withDensity_pullback _ hp (Measure.measurable_rnDeriv _ _),hm]
  exact Measure.withDensity_rnDeriv_eq _ _ hν

theorem baseDensityRow_finite {p : X → B} (hp : Measurable p) {m : Measure B} [IsFiniteMeasure m]
    {ρ : Measure X} (hm : ρ.map p = m) {ν : Measure B} [IsFiniteMeasure ν] (hν : ν ≪ m) :
    IsFiniteMeasure (baseDensityRow p m ρ ν) :=
  measure_solidHull_finite hp ((baseDensityRow_map hp hm hν).trans_le (le_rfl : ν ≤ ν))

theorem baseDensityRow_mass {p : X → B} (hp : Measurable p) {m : Measure B} [IsFiniteMeasure m]
    {ρ : Measure X} (hm : ρ.map p = m) {ν : Measure B} [IsFiniteMeasure ν] (hν : ν ≪ m) :
    baseDensityRow p m ρ ν univ = ν univ := by
  rw [← Set.preimage_univ (f := p), ← Measure.map_apply hp MeasurableSet.univ, baseDensityRow_map hp hm hν]

theorem baseDensityRow_add {p : X → B} (hp : Measurable p) {m : Measure B} [IsFiniteMeasure m]
    {ρ : Measure X} (hm : ρ.map p = m) (μ ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    baseDensityRow p m ρ (μ + ν) = baseDensityRow p m ρ μ + baseDensityRow p m ρ ν := by
  have he := Measure.rnDeriv_add μ ν m
  rw [← hm] at he
  have h := ae_of_ae_map hp.aemeasurable he
  rw [hm] at h
  refine (withDensity_congr_ae h).trans ?_
  change ρ.withDensity ((μ.rnDeriv m ∘ p) + (ν.rnDeriv m ∘ p)) = _
  exact withDensity_add_left ((Measure.measurable_rnDeriv _ _).comp hp) _

theorem baseDensityRow_smul {p : X → B} (hp : Measurable p) {m : Measure B} [IsFiniteMeasure m]
    {ρ : Measure X} (hm : ρ.map p = m) (c : ℝ≥0) (ν : Measure B) [IsFiniteMeasure ν] :
    baseDensityRow p m ρ (c • ν) = c • baseDensityRow p m ρ ν := by
  have he := Measure.rnDeriv_smul_left ν m c
  rw [← hm] at he
  have h := ae_of_ae_map hp.aemeasurable he
  rw [hm] at h
  refine (withDensity_congr_ae h).trans ?_
  exact withDensity_smul (c : ℝ≥0∞) ((Measure.measurable_rnDeriv _ _).comp hp)

theorem baseDensityRow_mono {p : X → B} (hp : Measurable p) {m : Measure B} [IsFiniteMeasure m]
    {ρ : Measure X} (hm : ρ.map p = m) {μ ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≤ ν) :
    baseDensityRow p m ρ μ ≤ baseDensityRow p m ρ ν := by
  have he := baseDensityRow_add hp hm (ν - μ) μ
  rw [Measure.sub_add_cancel_of_le h] at he
  exact (Measure.le_add_left le_rfl).trans_eq he.symm

theorem baseDensityRow_inf {p : X → B} (hp : Measurable p) {m : Measure B} [IsFiniteMeasure m]
    {ρ : Measure X} (hm : ρ.map p = m) {μ ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ ≪ m) (hν : ν ≪ m) :
    baseDensityRow p m ρ (μ ⊓ ν) = baseDensityRow p m ρ μ ⊓ baseDensityRow p m ρ ν := by
  let E := baseDensityRow p m ρ
  have hk : μ ⊓ ν ≪ m := (Measure.absolutelyContinuous_of_le inf_le_left).trans hμ
  let : IsFiniteMeasure (E (μ ⊓ ν)) := baseDensityRow_finite hp hm hk
  let : IsFiniteMeasure (E μ) := baseDensityRow_finite hp hm hμ
  let : IsFiniteMeasure (E ν) := baseDensityRow_finite hp hm hν
  let w := E μ ⊓ E ν
  have hle : E (μ ⊓ ν) ≤ w := le_inf (baseDensityRow_mono hp hm inf_le_left)
    (baseDensityRow_mono hp hm inf_le_right)
  have hl : w.map p ≤ μ := (Measure.map_mono (inf_le_left : w ≤ E μ) hp).trans_eq
    (baseDensityRow_map hp hm hμ)
  have hr : w.map p ≤ ν := (Measure.map_mono (inf_le_right : w ≤ E ν) hp).trans_eq
    (baseDensityRow_map hp hm hν)
  have hw : w univ ≤ (μ ⊓ ν) univ := by
    simpa only [Measure.map_apply hp MeasurableSet.univ, preimage_univ] using (le_inf hl hr) univ
  exact Measure.eq_of_le_of_measure_univ_eq hle (le_antisymm (hle _)
    (hw.trans_eq (baseDensityRow_mass hp hm hk).symm))

theorem baseDensityRow_TVDistance {p : X → B} (hp : Measurable p) {m : Measure B} [IsFiniteMeasure m]
    {ρ : Measure X} (hm : ρ.map p = m) {μ ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ ≪ m) (hν : ν ≪ m) :
    letI := baseDensityRow_finite hp hm hμ
    letI := baseDensityRow_finite hp hm hν
    ((baseDensityRow p m ρ μ).toSignedMeasure - (baseDensityRow p m ρ ν).toSignedMeasure).totalVariation univ =
      (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation univ := by
  let := baseDensityRow_finite hp hm hμ
  let := baseDensityRow_finite hp hm hν
  have h := finite_signed_diff_TV_add_meet (baseDensityRow p m ρ μ) (baseDensityRow p m ρ ν)
  have hk : μ ⊓ ν ≪ m := (Measure.absolutelyContinuous_of_le inf_le_left).trans hμ
  rw [← baseDensityRow_inf hp hm hμ hν, baseDensityRow_mass hp hm hμ, baseDensityRow_mass hp hm hν,
    baseDensityRow_mass hp hm hk] at h
  have hh := h.trans (finite_signed_diff_TV_add_meet μ ν).symm
  exact (ENNReal.add_left_inj (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top (μ ⊓ ν) univ,measure_ne_top (μ ⊓ ν) univ⟩)).mp hh

theorem baseDensityRow_base_self {p : X → B} (hp : Measurable p) {m : Measure B} [IsFiniteMeasure m]
    {ρ : Measure X} (hm : ρ.map p = m) : baseDensityRow p m ρ m = ρ := by
  have hr : m.rnDeriv m =ᵐ[m] 1 := Measure.rnDeriv_self _
  rw [← hm] at hr
  have h := ae_of_ae_map hp.aemeasurable hr
  rw [hm] at h
  exact (withDensity_congr_ae h).trans withDensity_one

#print axioms baseDensityRow_TVDistance
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X B Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
set_option maxHeartbeats 600000

/-- The physical marked paste condition of the book. -/
def MarkedBasePasting (P : Y → Measure X) (T : Y → Measure Ω) (p : X → B) (q : Ω → B) : Prop :=
  ∀ A : Set B, MeasurableSet A → ∀ y z w : Y,
    P w = (P y).restrict (p ⁻¹' A) + (P z).restrict (p ⁻¹' Aᶜ) →
      T w = (T y).restrict (q ⁻¹' A) + (T z).restrict (q ⁻¹' Aᶜ)

theorem markedImages_eq_of_source_eq (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (T y)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    {y z : Y} (hMass : T y univ = T z univ) (h : P y = P z) : T y = T z := by
  have hh := hT y z
  rw [h] at hh
  have he : (T y ⊓ T z) univ = T y univ := by
    have h' : (T y univ).toReal = ((T y ⊓ T z) univ).toReal := by
      unfold overlapDistance at hh
      rw [inf_idem, sub_self] at hh
      exact sub_eq_zero.mp hh
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal h'.symm
  exact (Measure.eq_of_le_of_measure_univ_eq inf_le_left he).symm.trans
    (Measure.eq_of_le_of_measure_univ_eq inf_le_right (he.trans hMass))

theorem markedForcedRows_coincide (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (T y)] {p : X → B} {q : Ω → B}
    (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    (hm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hP : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    {R : Set B} (hR : MeasurableSet R) (hTrace : UniformForcedTrace P p R) (y z : Y) :
    (T y).restrict (q ⁻¹' R) = (T z).restrict (q ⁻¹' R) := by
  have hb : MeasurableSet[(measurablePullbackBase hp).sigma] (p ⁻¹' R) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨R,hR,rfl⟩
  obtain ⟨w,hw⟩ := hF _ hb y z
  have hw' : P w = (P y).restrict (p ⁻¹' R) + (P z).restrict (p ⁻¹' Rᶜ) := hw
  have hwe : P w = P z := hw'.trans
    ((congrArg (fun σ : Measure X => σ + (P z).restrict (p ⁻¹' Rᶜ))
      (forcedSourceRows_coincide P hp m hm hR hTrace y z)).trans
      (Measure.restrict_add_restrict_compl (hp hR)))
  have hmw : T w univ = T z univ := by
    rw [← preimage_univ (f := q),← Measure.map_apply hq MeasurableSet.univ,
      ← Measure.map_apply hq MeasurableSet.univ,hqm w,hqm z]
  have hImg := markedImages_eq_of_source_eq P T hT hmw hwe
  have ht := hP R hR y z w hw'
  have hRestriction := congrArg (fun σ : Measure Ω => σ.restrict (q ⁻¹' R)) (hImg.symm.trans ht)
  rw [Measure.restrict_add,Measure.restrict_restrict (hq hR),Measure.restrict_restrict (hq hR),
    inter_self, ← preimage_inter,inter_compl_self,preimage_empty,Measure.restrict_empty,add_zero] at hRestriction
  exact hRestriction.symm

/-- A positive law in the generated band, supported on a forced patch,
is the base-density perturbation of the common source row. -/
theorem forcedSource_is_baseDensityRow (P : Y → Measure X) [∀ y, IsFiniteMeasure (P y)]
    {p : X → B} (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m)
    {R : Set B} (hR : MeasurableSet R) (hTrace : UniformForcedTrace P p R) (y : Y)
    {ν : Measure X} [IsFiniteMeasure ν] (hν : ν ≪ (P y).restrict (p ⁻¹' R)) :
    baseDensityRow p (m.restrict R) ((P y).restrict (p ⁻¹' R)) (ν.map p) = ν := by
  let r := (P y).restrict (p ⁻¹' R)
  have hr : r.map p = m.restrict R := by
    change ((P y).restrict (p ⁻¹' R)).map p = _
    rw [← Measure.restrict_map hp hR,hm]
  have hνm : ν.map p ≪ m.restrict R := by
    rw [←hr]
    exact hν.map hp
  let ξ := baseDensityRow p (m.restrict R) r (ν.map p)
  have hrOpt : CountablyGeneratedAC P r := (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self
  have eq_r (σ : Measure X) (ha : σ ≪ r) : σ.restrict (p ⁻¹' R) = σ := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply ha.ae_le
    exact ae_restrict_mem (hp hR)
  exact measure_eq_of_uniformForcedTrace hp hR hTrace
    (hrOpt.trans_ac (baseDensityRow_AC p (m.restrict R) r (ν.map p))) (hrOpt.trans_ac hν)
    (eq_r ξ (baseDensityRow_AC p (m.restrict R) r (ν.map p))) (eq_r ν hν) (baseDensityRow_map hp hr hνm)

#print axioms markedForcedRows_coincide
#print axioms forcedSource_is_baseDensityRow
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X B Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
set_option maxHeartbeats 600000

noncomputable def recodeByBase (p : X → B) (q : Ω → B) (m : Measure B) (θ : Measure Ω)
    (ν : Measure X) : Measure Ω := baseDensityRow q m θ (ν.map p)

theorem recodeByBase_add {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
    {m : Measure B} [IsFiniteMeasure m] {θ : Measure Ω} (hm : θ.map q = m)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    recodeByBase p q m θ (μ + ν) = recodeByBase p q m θ μ + recodeByBase p q m θ ν := by
  simp only [recodeByBase,Measure.map_add _ _ hp]
  exact baseDensityRow_add hq hm _ _

theorem recodeByBase_smul {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
    {m : Measure B} [IsFiniteMeasure m] {θ : Measure Ω} (hm : θ.map q = m)
    (c : ℝ≥0) (ν : Measure X) [IsFiniteMeasure ν] :
    recodeByBase p q m θ (c • ν) = c • recodeByBase p q m θ ν := by
  simp only [recodeByBase,Measure.map_smul c hp.aemeasurable]
  exact baseDensityRow_smul hq hm _ _

theorem recodeByBase_is_baseLinear {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
    {m : Measure B} [IsFiniteMeasure m] {r : Measure X} {θ : Measure Ω}
    (hr : r.map p = m) (hθ : θ.map q = m)
    {f : B → ℝ≥0∞} (hf : Measurable f) :
    recodeByBase p q m θ (r.withDensity (f ∘ p)) = θ.withDensity (f ∘ q) := by
  rw [recodeByBase,map_withDensity_pullback _ hp hf,hr]
  have he := Measure.rnDeriv_withDensity m hf
  rw [← hθ] at he
  have he' := ae_of_ae_map hq.aemeasurable he
  rw [hθ] at he'
  exact withDensity_congr_ae he'

structure MarkedForcedComponentSpec {p : X → B} {q : Ω → B} (m : Measure B)
    (r : Measure X) (θ : Measure Ω) (D : Measure Ω → Measure X) (I : Measure X → Measure Ω) : Prop where
  decodeAC : ∀ ν, D ν ≪ r
  sectionAC : ∀ ν, I ν ≪ θ
  decodeBase : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], ν ≪ θ → (D ν).map p = ν.map q
  sectionBase : ∀ (ν : Measure X) [IsFiniteMeasure ν], ν ≪ r → (I ν).map q = ν.map p
  decodeAdd : ∀ (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν], D (μ + ν) = D μ + D ν
  decodeSmul : ∀ (c : ℝ≥0) (ν : Measure Ω) [IsFiniteMeasure ν], D (c • ν) = c • D ν
  sectionAdd : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν], I (μ + ν) = I μ + I ν
  sectionSmul : ∀ (c : ℝ≥0) (ν : Measure X) [IsFiniteMeasure ν], I (c • ν) = c • I ν
  sectionFinite : ∀ (ν : Measure X) [IsFiniteMeasure ν], ν ≪ r → IsFiniteMeasure (I ν)
  recover : ∀ (ν : Measure X) [IsFiniteMeasure ν], ν ≪ r → D (I ν) = ν
  baseLinear : ∀ {f : B → ℝ≥0∞}, Measurable f → I (r.withDensity (f ∘ p)) = θ.withDensity (f ∘ q)
  sourceRow : D θ = r
  hostRow : I r = θ
  distance : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≪ r) (hν : ν ≪ r),
    letI := sectionFinite μ hμ
    letI := sectionFinite ν hν
    ((I μ).toSignedMeasure - (I ν).toSignedMeasure).totalVariation univ =
      (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation univ
  uniqueDecodeOnBand : ∀ (η : Measure Ω) [IsFiniteMeasure η], η ≪ θ →
    ∀ ν : Measure X, ν ≪ r → ν.map p = η.map q → ν = D η
  uniqueSectionByBaseLinearity : ∀ (I' : Measure X → Measure Ω),
    (∀ {f : B → ℝ≥0∞}, Measurable f → I' (r.withDensity (f ∘ p)) = θ.withDensity (f ∘ q)) →
    ∀ (ν : Measure X) [IsFiniteMeasure ν], ν ≪ r → I' ν = I ν

theorem markedForcedComponent_of_trace (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B) [IsFiniteMeasure m]
    (hm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    {R : Set B} (hR : MeasurableSet R) (hTrace : UniformForcedTrace P p R) (y : Y) :
    let mR := m.restrict R
    let r := (P y).restrict (p ⁻¹' R)
    let θ := (T y).restrict (q ⁻¹' R)
    MarkedForcedComponentSpec (p := p) (q := q) mR r θ
      (recodeByBase q p mR r) (recodeByBase p q mR θ) := by
  let mR := m.restrict R
  let r := (P y).restrict (p ⁻¹' R)
  let θ := (T y).restrict (q ⁻¹' R)
  let D := recodeByBase q p mR r
  let I := recodeByBase p q mR θ
  have hr : r.map p = mR := by
    change ((P y).restrict (p ⁻¹' R)).map p = _
    rw [←Measure.restrict_map hp hR, hm y]
  have hθ : θ.map q = mR := by
    change ((T y).restrict (q ⁻¹' R)).map q = _
    rw [←Measure.restrict_map hq hR, hqm y]
  have hsource (ν : Measure X) [IsFiniteMeasure ν] (hν : ν ≪ r) :
      baseDensityRow p mR r (ν.map p) = ν :=
    forcedSource_is_baseDensityRow P hp m hm hR hTrace y hν
  have hpac (ν : Measure X) (hν : ν ≪ r) : ν.map p ≪ mR := hr ▸ hν.map hp
  have hqac (ν : Measure Ω) (hν : ν ≪ θ) : ν.map q ≪ mR := hθ ▸ hν.map hq
  have hdecode (ν : Measure Ω) [IsFiniteMeasure ν] (hν : ν ≪ θ) : (D ν).map p = ν.map q :=
    baseDensityRow_map hp hr (hqac ν hν)
  have hsection (ν : Measure X) [IsFiniteMeasure ν] (hν : ν ≪ r) : (I ν).map q = ν.map p :=
    baseDensityRow_map hq hθ (hpac ν hν)
  have hfin (ν : Measure X) [IsFiniteMeasure ν] (hν : ν ≪ r) : IsFiniteMeasure (I ν) :=
    baseDensityRow_finite hq hθ (hpac ν hν)
  refine ⟨fun ν => baseDensityRow_AC p mR r _, fun ν => baseDensityRow_AC q mR θ _,
    hdecode,hsection,recodeByBase_add hq hp hr,recodeByBase_smul hq hp hr,
    recodeByBase_add hp hq hθ,recodeByBase_smul hp hq hθ,hfin,?_,recodeByBase_is_baseLinear hp hq hr hθ,?_,?_,?_,?_,?_⟩
  · intro ν _ hν
    change baseDensityRow p mR r ((I ν).map q) = ν
    rw [hsection ν hν]
    exact hsource ν hν
  · change baseDensityRow p mR r (θ.map q) = r
    rw [hθ]
    exact baseDensityRow_base_self hp hr
  · change baseDensityRow q mR θ (r.map p) = θ
    rw [hr]
    exact baseDensityRow_base_self hq hθ
  · intro μ ν _ _ hμ hν
    let := hfin μ hμ
    let := hfin ν hν
    let : IsFiniteMeasure (baseDensityRow p mR r (μ.map p)) := baseDensityRow_finite hp hr (hpac μ hμ)
    let : IsFiniteMeasure (baseDensityRow p mR r (ν.map p)) := baseDensityRow_finite hp hr (hpac ν hν)
    exact (baseDensityRow_TVDistance hq hθ (hpac μ hμ) (hpac ν hν)).trans
      ((baseDensityRow_TVDistance hp hr (hpac μ hμ) (hpac ν hν)).symm.trans
        (congrArg (fun s : SignedMeasure X => s.totalVariation univ)
          (congrArg₂ (· - ·) (finite_signed_conversion_congr (hsource μ hμ))
            (finite_signed_conversion_congr (hsource ν hν)))))
  · intro η _ hη ν hν hme
    have hAC : D η ≪ r := baseDensityRow_AC p mR r _
    have hG : CountablyGeneratedAC P r := (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self
    have hlocal (ξ : Measure X) (ha : ξ ≪ r) : ξ.restrict (p ⁻¹' R) = ξ :=
      Measure.restrict_eq_self_of_ae_mem (ha.ae_le (ae_restrict_mem (hp hR)))
    exact measure_eq_of_uniformForcedTrace hp hR hTrace (hG.trans_ac hν) (hG.trans_ac hAC)
      (hlocal _ hν) (hlocal _ hAC) (hme.trans (hdecode η hη).symm)
  · intro I' hI' ν _ hν
    let f := (ν.map p).rnDeriv mR
    have hf : Measurable f := Measure.measurable_rnDeriv _ _
    have he : r.withDensity (f ∘ p) = ν := hsource ν hν
    exact (congrArg I' he.symm).trans ((hI' hf).trans
      ((recodeByBase_is_baseLinear hp hq hr hθ hf).symm.trans (congrArg I he)))

#print axioms markedForcedComponent_of_trace
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X B Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
set_option maxHeartbeats 600000

theorem CountablyGeneratedAC.restrict_family {P : Y → Measure X} {ν : Measure X}
    (hν : CountablyGeneratedAC P ν) {C : Set X} (hC : MeasurableSet C) :
    CountablyGeneratedAC (fun y => (P y).restrict C) (ν.restrict C) := by
  obtain ⟨J,hJ,hac⟩ := hν
  refine ⟨J,hJ,?_⟩
  have h := hac.restrict C
  rwa [Measure.restrict_sum _ hC] at h

theorem supported_by_base_restriction {p : X → B} (hp : Measurable p) {m : Measure B} {A : Set B}
    (hA : MeasurableSet A) {ν : Measure X} (hν : ν.map p = m.restrict A) :
    ν.restrict (p ⁻¹' A) = ν := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply ae_iff.mpr
  have h : {x | x ∉ p ⁻¹' A} = p ⁻¹' Aᶜ := rfl
  rw [h,← Measure.map_apply hp hA.compl,hν,Measure.restrict_apply hA.compl,compl_inter_self,measure_empty]

theorem generatedComplete_restrictBase (P : Y → Measure X) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : X → B} (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
    (hm : ∀ y, (P y).map p = m) (hFull : GeneratedCompleteLiftFamily P p m)
    {A : Set B} (hA : MeasurableSet A) :
    GeneratedCompleteLiftFamily (fun y => (P y).restrict (p ⁻¹' A)) p (m.restrict A) := by
  intro ν _ hν hMap
  let y₀ : Y := Classical.choice ‹Nonempty Y›
  let e := (P y₀).restrict (p ⁻¹' Aᶜ)
  have hG : CountablyGeneratedAC P ν :=
    hν.of_generators (fun y => (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self)
  have hE : CountablyGeneratedAC P e := (CountablyGeneratedAC.generator P y₀).mono Measure.restrict_le_self
  have he : e.map p = m.restrict Aᶜ := by
    change ((P y₀).restrict (p ⁻¹' Aᶜ)).map p = _
    rw [← Measure.restrict_map hp hA.compl,hm y₀]
  have hu : (ν + e).map p = m := by
    rw [Measure.map_add _ _ hp,hMap,he,Measure.restrict_add_restrict_compl hA]
  obtain ⟨z,hz⟩ := hFull (ν + e) (hG.add hE) hu
  refine ⟨z,?_⟩
  change (P z).restrict (p ⁻¹' A) = ν
  rw [hz,Measure.restrict_add,supported_by_base_restriction hp hA hMap]
  have hz : e.restrict (p ⁻¹' A) = 0 := by
    change ((P y₀).restrict (p ⁻¹' Aᶜ)).restrict (p ⁻¹' A) = _
    rw [Measure.restrict_restrict (hp hA), ← preimage_inter,inter_compl_self,preimage_empty,Measure.restrict_empty]
  rw [hz,add_zero]

theorem generatedComplete_implies_paste (P : Y → Measure X) [∀ y, IsFiniteMeasure (P y)]
    {p : X → B} (hp : Measurable p) (m : Measure B)
    (hm : ∀ y, (P y).map p = m) (hFull : GeneratedCompleteLiftFamily P p m) :
    PastingsClosed (measurablePullbackBase hp) P := by
  intro E hE y z
  obtain ⟨C,hC,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  apply hFull
  · exact ((CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self).add
      ((CountablyGeneratedAC.generator P z).mono Measure.restrict_le_self)
  · rw [Measure.map_add _ _ hp,← Measure.restrict_map hp hC, ← preimage_compl,
      ← Measure.restrict_map hp hC.compl,hm y,hm z,Measure.restrict_add_restrict_compl hC]

theorem singularRowsOnBranch_restrictBase (P : Y → Measure X) [∀ y, IsFiniteMeasure (P y)]
    {p : X → B} (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
    {A : Set B} (hA : MeasurableSet A)
    (hFull : GeneratedCompleteLiftFamily (fun y => (P y).restrict (p ⁻¹' A)) p (m.restrict A))
    {ρ η : Measure X} (hρ : PartialAvailableRow P p m A ρ) (hη : PartialAvailableRow P p m A η)
    (hs : ρ ⟂ₘ η) :
    SingularRowsOnCuts (measurablePullbackBase hp) (fun y => (P y).restrict (p ⁻¹' A)) := by
  have hρr := supported_by_base_restriction hp hA hρ.2
  have hηr := supported_by_base_restriction hp hA hη.2
  have hρG := hρ.1.restrict_family (hp hA)
  have hηG := hη.1.restrict_family (hp hA)
  rw [hρr] at hρG
  rw [hηr] at hηG
  let : IsFiniteMeasure ρ := measure_solidHull_finite hp hρ.2.le
  let : IsFiniteMeasure η := measure_solidHull_finite hp hη.2.le
  obtain ⟨y,hy⟩ := hFull ρ hρG hρ.2
  obtain ⟨z,hz⟩ := hFull η hηG hη.2
  intro E hE
  refine ⟨y,z,?_⟩
  simp only at hy hz
  change ((P y).restrict (p ⁻¹' A)).restrict E ⟂ₘ ((P z).restrict (p ⁻¹' A)).restrict E
  rw [hy,hz]
  exact hs.mono Measure.restrict_le_self Measure.restrict_le_self

theorem finite_measure_inf_add_common (μ ν e : Measure X) [IsFiniteMeasure e] :
    (μ + e) ⊓ (ν + e) = (μ ⊓ ν) + e := by
  let w := (μ + e) ⊓ (ν + e)
  have he : e ≤ w := le_inf (Measure.le_add_left le_rfl) (Measure.le_add_left le_rfl)
  have hw : w - e + e = w := Measure.sub_add_cancel_of_le he
  have ha : w - e ≤ μ := finite_measure_add_le_cancel_right (hw.trans_le inf_le_left)
  have hb : w - e ≤ ν := finite_measure_add_le_cancel_right (hw.trans_le inf_le_right)
  exact le_antisymm (hw.symm.trans_le (add_le_add (le_inf ha hb) (le_rfl : e ≤ e)))
    (le_inf (add_le_add inf_le_left le_rfl) (add_le_add inf_le_right le_rfl))

theorem overlapDistance_add_common (μ ν e : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure e] :
    overlapDistance (μ + e) (ν + e) = overlapDistance μ ν := by
  unfold overlapDistance
  rw [finite_measure_inf_add_common,Measure.add_apply,Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top e _),
    ENNReal.toReal_add (measure_ne_top (μ ⊓ ν) _) (measure_ne_top e _)]
  exact add_sub_add_right_eq_sub _ _ _

theorem markedBranch_isometry_of_forced (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
    (m : Measure B) (hm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hP : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    {A : Set B} (hA : MeasurableSet A) (hTrace : UniformForcedTrace P p Aᶜ) (y z : Y) :
    overlapDistance ((T y).restrict (q ⁻¹' A)) ((T z).restrict (q ⁻¹' A)) =
      overlapDistance ((P y).restrict (p ⁻¹' A)) ((P z).restrict (p ⁻¹' A)) := by
  let e := (T y).restrict (q ⁻¹' Aᶜ)
  let f := (P y).restrict (p ⁻¹' Aᶜ)
  have hTa : (T y).restrict (q ⁻¹' A) + e = T y := Measure.restrict_add_restrict_compl (hq hA)
  have hTz : (T z).restrict (q ⁻¹' A) + e = T z :=
    (congrArg (fun σ : Measure Ω => (T z).restrict (q ⁻¹' A) + σ)
      (markedForcedRows_coincide P T hp hq m hm hqm hF hP hT hA.compl hTrace y z)).trans
        (Measure.restrict_add_restrict_compl (hq hA))
  have hPa : (P y).restrict (p ⁻¹' A) + f = P y := Measure.restrict_add_restrict_compl (hp hA)
  have hPz : (P z).restrict (p ⁻¹' A) + f = P z :=
    (congrArg (fun σ : Measure X => (P z).restrict (p ⁻¹' A) + σ)
      (forcedSourceRows_coincide P hp m hm hA.compl hTrace y z)).trans
        (Measure.restrict_add_restrict_compl (hp hA))
  exact (overlapDistance_add_common _ _ e).symm.trans
    ((congrArg₂ overlapDistance hTa hTz).trans ((hT y z).trans
      ((congrArg₂ overlapDistance hPa hPz).symm.trans (overlapDistance_add_common _ _ f))))

#print axioms generatedComplete_restrictBase
#print axioms markedBranch_isometry_of_forced
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X B Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
set_option maxHeartbeats 600000

/-- The actual maximal branching patch and its complementary marked
rank-one component. The branching clause is obtained from Phase 13
after restriction; no global signed assembly is asserted here. -/
theorem original_marked_rank_split_and_forced_extension (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] [Nonempty Y]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hFull : GeneratedCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hP : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z)) (y₀ : Y) :
    ∃ (J : Set (AvailabilityCrossTest X Y)), J.Countable ∧
      let A := ⋃ j : J, availabilityCross P p m j.1
      let r := (P y₀).restrict (p ⁻¹' Aᶜ)
      let θ := (T y₀).restrict (q ⁻¹' Aᶜ)
      let mR := m.restrict Aᶜ
      let P' (y : Y) := (P y).restrict (p ⁻¹' A)
      let T' (y : Y) := (T y).restrict (q ⁻¹' A)
      MeasurableSet A ∧ (∀ i, m (availabilityCross P p m i \ A) = 0) ∧
      UniformForcedTrace P p Aᶜ ∧
      (∃ ρ η, PartialAvailableRow P p m A ρ ∧ PartialAvailableRow P p m A η ∧ ρ ⟂ₘ η) ∧
      (∀ C : Set B, MeasurableSet C → ∀ ρ η,
        PartialAvailableRow P p m C ρ → PartialAvailableRow P p m C η → ρ ⟂ₘ η → m (Aᶜ ∩ C) = 0) ∧
      (∀ y, (P y).restrict (p ⁻¹' Aᶜ) = r ∧ (T y).restrict (q ⁻¹' Aᶜ) = θ) ∧
      MarkedForcedComponentSpec (p := p) (q := q) mR r θ (recodeByBase q p mR r) (recodeByBase p q mR θ) ∧
      ∃ (D : (μ : Measure Ω) → [IsFiniteMeasure μ] → Measure X)
        (SD : signedGeneratedBand T' →ₗ[ℝ] signedGeneratedBand P') (E : Measure X → Measure Ω),
        OriginalEventDecoderSpec (measurablePullbackBase hp) P' T' D ∧
        NonlinearMeasureSolidExtensionSpec P' p hp (m.restrict A) T' D SD E := by

  obtain ⟨J,hJ,hA,hcover,hTrace,ρ,η,hρ,hη,hs⟩ := availability_rank_one_branch_split P hp m hm
  let A := ⋃ j : J, availabilityCross P p m j.1
  let P' (y : Y) := (P y).restrict (p ⁻¹' A)
  let T' (y : Y) := (T y).restrict (q ⁻¹' A)
  let : ∀ y, IsFiniteMeasure (P' y) := fun _ => inferInstanceAs (IsFiniteMeasure ((P _).restrict _))
  let : ∀ y, IsFiniteMeasure (T' y) := fun _ => inferInstanceAs (IsFiniteMeasure ((T _).restrict _))
  have hpm (y : Y) : (P' y).map p = m.restrict A := by
    change ((P y).restrict (p ⁻¹' A)).map p = _
    rw [← Measure.restrict_map hp hA, hm y]
  have htm (y : Y) : (T' y).map q = m.restrict A := by
    change ((T y).restrict (q ⁻¹' A)).map q = _
    rw [← Measure.restrict_map hq hA, hqm y]
  have hMass (y : Y) : T' y univ = P' y univ := by
    have he := congrArg (fun σ : Measure B => σ univ) ((htm y).trans (hpm y).symm)
    simpa only [Measure.map_apply hp MeasurableSet.univ, Measure.map_apply hq MeasurableSet.univ, preimage_univ] using he
  have hFull' : GeneratedCompleteLiftFamily P' p (m.restrict A) :=
    generatedComplete_restrictBase P hp m hm hFull hA
  have hSing : SingularRowsOnCuts (measurablePullbackBase hp) P' :=
    singularRowsOnBranch_restrictBase P hp m hA hFull' hρ hη hs
  have hIso (y z : Y) : overlapDistance (T' y) (T' z) = overlapDistance (P' y) (P' z) :=
    markedBranch_isometry_of_forced P T hp hq m hm hqm hF hP hT hA hTrace y z
  refine ⟨J,hJ,hA,hcover,hTrace,⟨ρ,η,hρ,hη,hs⟩,?_,?_,?_,?_⟩
  · intro C hC ρ' η' hρ' hη' hsing
    exact forced_part_of_singular_partial_rows_null P hp m hA.compl hC hTrace hρ' hη' hsing
  · intro y
    exact ⟨forcedSourceRows_coincide P hp m hm hA.compl hTrace y y₀,
      markedForcedRows_coincide P T hp hq m hm hqm hF hP hT hA.compl hTrace y y₀⟩
  · exact markedForcedComponent_of_trace P T hp hq m hm hqm hA.compl hTrace y₀
  · exact original_nonlinear_solid_extension_of_branching_isometry P' hp (m.restrict A) hpm hFull'
      (generatedComplete_implies_paste P' hp (m.restrict A) hpm hFull') hSing T' hIso hMass

#print axioms original_marked_rank_split_and_forced_extension
end InvariantsAndUniversality.MeasureGeometry

end
