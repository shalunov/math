module
public import DisjointObservations
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

public section
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]

def finiteWeightFloor (N : X → ℕ) (g : ℕ → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨅ j, if j < N x then min 1 (g j x) else 1

theorem finiteWeightFloor_measurable {N : X → ℕ} (hN : Measurable N)
    {g : ℕ → X → ℝ≥0∞} (hg : ∀ j, Measurable (g j)) :
    Measurable (finiteWeightFloor N g) := by
  apply Measurable.iInf
  intro j
  exact Measurable.ite (hN (Set.Countable.measurableSet (Set.to_countable {n : ℕ | j < n}))) (measurable_const.min (hg j)) measurable_const

theorem finiteWeightFloor_le_one (N : X → ℕ) (g : ℕ → X → ℝ≥0∞) (x : X) :
    finiteWeightFloor N g x ≤ 1 := by
  exact (iInf_le _ 0).trans (by split <;> simp)

theorem finiteWeightFloor_le_row {N : X → ℕ} (g : ℕ → X → ℝ≥0∞) {x : X} {j : ℕ}
    (hj : j < N x) : finiteWeightFloor N g x ≤ g j x :=
  (iInf_le _ j).trans (by simp [hj])

theorem finiteWeightFloor_min_row {N : X → ℕ} (g : ℕ → X → ℝ≥0∞) {x : X}
    (h : 0 < N x) : ∃ j, j < N x ∧ min 1 (g j x) = finiteWeightFloor N g x := by
  obtain ⟨j,hj,hmin⟩ := (Finset.range (N x)).exists_min_image (fun j => min 1 (g j x))
    ⟨0,Finset.mem_range.mpr h⟩
  have hj' := Finset.mem_range.mp hj
  refine ⟨j,hj',le_antisymm (le_iInf ?_) ((iInf_le _ j).trans_eq (ite_eq_left hj'))⟩
  intro i
  by_cases hi : i < N x
  · rw [ite_eq_left hi]
    exact hmin i (Finset.mem_range.mpr hi)
  · simp [hi]

theorem measurable_first_nat {E : X → ℕ → Prop}
    (hE : ∀ n, MeasurableSet {x | E x n}) :
    ∃ s : X → ℕ, Measurable s ∧ ∀ x, (∃ n, E x n) → E x (s x) := by
  classical
  let s (x : X) := if h : ∃ n, E x n then Nat.find h else 0
  have hA (i : ℕ) : MeasurableSet {x | E x i ∧ ∀ j < i, ¬ E x j} := by
    have he : {x | E x i ∧ ∀ j < i, ¬ E x j} =
      {x | E x i} ∩ ⋂ j : Fin i, {x | E x j}ᶜ := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
        exact and_congr_right (fun _ => ⟨fun h j => h j j.isLt,fun h j hj => h ⟨j,hj⟩⟩)
    rw [he]
    exact (hE i).inter (MeasurableSet.iInter fun j => (hE j).compl)
  have hb : MeasurableSet (⋃ i, {x | E x i}) := MeasurableSet.iUnion hE
  refine ⟨s,measurable_to_countable (fun x => ?_),fun x h => by simpa [s,h] using Nat.find_spec h⟩
  let i := s x
  change MeasurableSet (s ⁻¹' {i})
  have he : s ⁻¹' {i} = {x | E x i ∧ ∀ j < i, ¬ E x j} ∪
      (if i = 0 then (⋃ n, {x | E x n})ᶜ else ∅) := by
    ext z
    by_cases hz : ∃ j, E z j
    · have hu : z ∈ ⋃ n, {x | E x n} := mem_iUnion.mpr hz
      suffices Nat.find hz = i ↔ E z i ∧ ∀ j < i, ¬ E z j by
        by_cases hi : i = 0 <;> simpa [s,hz,hi,hu] using this
      constructor
      · intro hi
        rw [← hi]
        exact ⟨Nat.find_spec hz,fun j hj => Nat.find_min hz hj⟩
      · rintro ⟨hi,hn⟩
        exact le_antisymm (Nat.find_min' hz hi)
          (not_lt.mp fun hh => hn _ hh (Nat.find_spec hz))
    · have hu : z ∉ ⋃ n, {x | E x n} := fun h => hz (mem_iUnion.mp h)
      by_cases hi : i = 0 <;> simp_all [s,eq_comm]
  rw [he]
  exact (hA i).union (by split; exact hb.compl; exact MeasurableSet.empty)

theorem finiteWeightFloor_selection {N : X → ℕ} (hN : Measurable N)
    {g : ℕ → X → ℝ≥0∞} (hg : ∀ j, Measurable (g j)) :
    ∃ s : X → ℕ, Measurable s ∧ ∀ x, 0 < N x →
       s x < N x ∧ min 1 (g (s x) x) = finiteWeightFloor N g x := by
  apply measurable_first_nat (E := fun x j => j < N x ∧ min 1 (g j x) = finiteWeightFloor N g x)
    (fun j => (hN (Set.Countable.measurableSet (Set.to_countable {n : ℕ | j < n}))).inter
      (measurableSet_eq_fun (measurable_const.min (hg j)) (finiteWeightFloor_measurable hN hg)))
    |>.imp
  intro s hs
  exact ⟨hs.1,fun x h => hs.2 x (finiteWeightFloor_min_row g h)⟩

def finiteUniformWeight (N : X → ℕ) (j : ℕ) (x : X) : ℝ≥0∞ :=
  if j < N x then (N x : ℝ≥0∞)⁻¹ else 0

theorem finiteUniformWeight_measurable {N : X → ℕ} (hN : Measurable N) (j : ℕ) :
    Measurable (finiteUniformWeight N j) :=
  (measurable_of_countable (f := fun n : ℕ => if j < n then (n : ℝ≥0∞)⁻¹ else 0)).comp hN

theorem finiteUniformWeight_sum {N : X → ℕ} {x : X} (hx : 0 < N x) :
    (∑' j, finiteUniformWeight N j x) = 1 := by
  rw [tsum_eq_sum (s := Finset.range (N x)) (fun j hj => by simpa [finiteUniformWeight] using hj)]
  calc
    _ = ∑ _ ∈ Finset.range (N x), (N x : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)
    _ = (N x : ℝ≥0∞) * (N x : ℝ≥0∞)⁻¹ := by simp [nsmul_eq_mul]
    _ = 1 := ENNReal.mul_inv_cancel (by simp [Nat.ne_of_gt hx]) (by simp)

theorem finiteWeightFloor_overlap {N : X → ℕ} (f g : ℕ → X → ℝ≥0∞) {x : X}
    (hzero : ∀ j, ¬ j < N x → f j x = 0) (h1 : ∑' j, f j x = 1) :
    finiteWeightFloor N g x ≤ ∑' j, min (f j x) (g j x) := by
  have hm (j : ℕ) : finiteWeightFloor N g x * f j x ≤ min (f j x) (g j x) := by
    by_cases hj : j < N x
    · have hf : f j x ≤ 1 := (ENNReal.le_tsum j).trans_eq h1
      exact le_min (by simpa using mul_le_mul' (finiteWeightFloor_le_one N g x) (le_rfl : f j x ≤ f j x))
        ((show finiteWeightFloor N g x * f j x ≤ finiteWeightFloor N g x by
          simpa using mul_le_mul' (le_rfl : finiteWeightFloor N g x ≤ finiteWeightFloor N g x) hf).trans
          (finiteWeightFloor_le_row g hj))
    · simp [hzero j hj]
  calc
    _ = finiteWeightFloor N g x * ∑' j, f j x := by rw [h1,mul_one]
    _ = ∑' j, finiteWeightFloor N g x * f j x := ENNReal.tsum_mul_left.symm
    _ ≤ _ := ENNReal.tsum_le_tsum hm

end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false

theorem finite_measure_restrict_meet (u v : Measure S) {C : Set S} (hC : MeasurableSet C) :
    (u ⊓ v).restrict C = u.restrict C ⊓ v.restrict C := by
  apply le_antisymm
  · exact le_inf (Measure.restrict_mono subset_rfl inf_le_left)
      (Measure.restrict_mono subset_rfl inf_le_right)
  let w := u.restrict C ⊓ v.restrict C
  have hs : w.restrict C = w := Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (show w Cᶜ = 0 from nonpos_iff_eq_zero.mp ((show w ≤ u.restrict C from inf_le_left) Cᶜ |>.trans
      (by simp [Measure.restrict_apply hC.compl]))))
  have hw : w ≤ u ⊓ v := le_inf
    ((inf_le_left : w ≤ u.restrict C).trans Measure.restrict_le_self)
    ((inf_le_right : w ≤ v.restrict C).trans Measure.restrict_le_self)
  exact hs.symm.trans_le (Measure.restrict_mono subset_rfl hw)

theorem finite_measure_density_order (r : Measure S) [SigmaFinite r]
    {f g : S → ℝ≥0∞} (hf : Measurable f) (h : r.withDensity f ≤ r.withDensity g) :
    f ≤ᵐ[r] g := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf
  intro B hB _
  simpa only [withDensity_apply _ hB] using h B

theorem finite_measure_density_meet (r : Measure S) [IsFiniteMeasure r]
    {f g : S → ℝ≥0∞} (_hf : Measurable f) (_hg : Measurable g)
    [IsFiniteMeasure (r.withDensity f)] :
    (r.withDensity f ⊓ r.withDensity g) = r.withDensity (fun x => min (f x) (g x)) := by
  let w := r.withDensity f ⊓ r.withDensity g
  have hw := (Measure.absolutelyContinuous_of_le (inf_le_left : w ≤ r.withDensity f)).trans
    (withDensity_absolutelyContinuous r f)
  have he : r.withDensity (w.rnDeriv r) = w := Measure.withDensity_rnDeriv_eq _ _ hw
  apply le_antisymm
  · rw [show r.withDensity f ⊓ r.withDensity g = w from rfl, ← he]
    apply withDensity_mono
    filter_upwards [finite_measure_density_order r (Measure.measurable_rnDeriv w r) (he.trans_le inf_le_left),
      finite_measure_density_order r (Measure.measurable_rnDeriv w r) (he.trans_le inf_le_right)]
      with x hxf hxg
    exact le_min hxf hxg
  · exact le_inf (withDensity_mono (ae_of_all _ (fun _ => min_le_left _ _)))
      (withDensity_mono (ae_of_all _ (fun _ => min_le_right _ _)))

theorem finite_measure_acPart_max (u r a : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure r]
    (ha : a ≤ u) (hac : a ≪ r) : a ≤ r.withDensity (u.rnDeriv r) := by
  obtain ⟨C,hC,h1,h2⟩ := Measure.mutuallySingular_singularPart u r
  have hca : a.restrict C = a := Measure.restrict_eq_self_of_ae_mem (by
    apply ae_iff.mpr
    change a Cᶜ = 0
    exact hac h2)
  have hr : (r.withDensity (u.rnDeriv r)).restrict C = r.withDensity (u.rnDeriv r) :=
    Measure.restrict_eq_self_of_ae_mem (by
      apply ae_iff.mpr
      change r.withDensity (u.rnDeriv r) Cᶜ = 0
      exact withDensity_absolutelyContinuous r (u.rnDeriv r) h2)
  have hzero : (u.singularPart r).restrict C = 0 := Measure.restrict_eq_zero.mpr h1
  have hu : u.restrict C = r.withDensity (u.rnDeriv r) := by
    nth_rw 1 [← Measure.rnDeriv_add_singularPart u r]
    rw [Measure.restrict_add,hr,hzero,add_zero]
  exact hca.symm.trans_le ((Measure.restrict_mono subset_rfl ha).trans_eq hu)

theorem finite_measure_meet_acPart (u r a : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure r]
    (ha : a ≪ r) : a ⊓ u = a ⊓ r.withDensity (u.rnDeriv r) :=
  le_antisymm (le_inf inf_le_left
    (finite_measure_acPart_max u r _ inf_le_right
      ((Measure.absolutelyContinuous_of_le inf_le_left).trans ha)))
    (inf_le_inf le_rfl (Measure.withDensity_rnDeriv_le u r))

theorem finite_measure_cutOverlap (u v : Measure S) {C : Set S} (hC : MeasurableSet C) :
    (u ⊓ v) univ =
      (u.restrict C ⊓ v.restrict C) univ + (u.restrict Cᶜ ⊓ v.restrict Cᶜ) univ := by
  rw [← finite_measure_restrict_meet u v hC,← finite_measure_restrict_meet u v hC.compl,
    ← Measure.add_apply,Measure.restrict_add_restrict_compl hC]

theorem finite_measure_supported_overlap (u v : Measure S) {C : Set S} (hC : MeasurableSet C)
    (hu : u Cᶜ = 0) : u ⊓ v = u ⊓ v.restrict C := by
  have hs (a : Measure S) (ha : a ≤ u) : a.restrict C = a :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (nonpos_iff_eq_zero.mp ((ha Cᶜ).trans hu.le)))
  exact le_antisymm (by
    rw [← hs _ inf_le_left,finite_measure_restrict_meet u v hC,hs _ le_rfl])
    (inf_le_inf le_rfl Measure.restrict_le_self)

theorem finite_measure_disjoint_sums_subordinate (a : ℕ → Measure S) (C : ℕ → Set S)
    (hC : ∀ j, MeasurableSet (C j)) (hd : Pairwise (Function.onFun Disjoint C))
    {u : Measure S} (ha : ∀ j, a j (C j)ᶜ = 0) (h : ∀ j, a j ≤ u) :
    Measure.sum a ≤ u := by
  have hs (j : ℕ) : a j ≤ u.restrict (C j) :=
    (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (ha j))).symm.trans_le
      (Measure.restrict_mono subset_rfl (h j))
  have hl : Measure.sum a ≤ Measure.sum (fun j => u.restrict (C j)) := by
    apply Measure.le_iff.2
    intro C hCm
    rw [Measure.sum_apply _ hCm,Measure.sum_apply _ hCm]
    exact ENNReal.tsum_le_tsum (fun j => hs j C)
  exact hl.trans ((Measure.restrict_iUnion hd hC).ge.trans Measure.restrict_le_self)

theorem finite_measure_inf_overlap_zero (a : ℕ → Measure S) (C : ℕ → Set S)
    (hC : ∀ j, MeasurableSet (C j)) (hd : Pairwise (Function.onFun Disjoint C))
    (ha : ∀ j, a j (C j)ᶜ = 0) (ξ : Measure S) [IsFiniteMeasure ξ] :
    (⨅ j, (a j ⊓ ξ) univ) = 0 := by
  let m := ⨅ j, (a j ⊓ ξ) univ
  by_contra hn
  have hsum : Measure.sum (fun j => a j ⊓ ξ) ≤ ξ :=
    finite_measure_disjoint_sums_subordinate _ C hC hd
      (fun j => nonpos_iff_eq_zero.mp (((inf_le_left : a j ⊓ ξ ≤ a j) (C j)ᶜ).trans (ha j).le)) (fun _ => inf_le_right)
  have he : ∞ ≤ ξ univ := by
    calc
      ∞ = ∑' _ : ℕ, m := (ENNReal.tsum_const_eq_top_of_ne_zero hn).symm
      _ ≤ ∑' j, (a j ⊓ ξ) univ := ENNReal.tsum_le_tsum (iInf_le _)
      _ = (Measure.sum fun j => a j ⊓ ξ) univ := (Measure.sum_apply _ MeasurableSet.univ).symm
      _ ≤ ξ univ := hsum _
  exact measure_ne_top ξ univ (top_le_iff.mp he)

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

theorem measure_equal_of_trace_map {p : S → X} (hp : Measurable p) (r u v : Measure S)
    (ht : ∀ C : Set S, MeasurableSet C → ∃ E : Set X, MeasurableSet E ∧ C =ᵐ[r] p ⁻¹' E)
    (hu : u ≪ r) (hv : v ≪ r) (hm : u.map p = v.map p) : u = v := by
  ext1 C hC
  obtain ⟨E,hE,he⟩ := ht C hC
  calc
    u C = u (p ⁻¹' E) := measure_congr (hu.ae_eq he)
    _ = v (p ⁻¹' E) := by rw [← Measure.map_apply hp hE,hm,Measure.map_apply hp hE]
    _ = v C := (measure_congr (hv.ae_eq he)).symm

variable {P : Y → Measure S} {p : S → X} {μ : Measure X} [IsFiniteMeasure μ]
variable {L : Set X} {N : X → ℕ}
variable (z : PositiveSimplexNormalForm P p μ L (fun j => L ∩ {x | j < N x}))
variable (hp : Measurable p) (hL : MeasurableSet L) (hN : Measurable N)

def finiteRowDensityLaw (z : PositiveSimplexNormalForm P p μ L (fun j => L ∩ {x | j < N x}))
    (f : ℕ → X → ℝ≥0∞) (j : ℕ) : Measure S := (z.row j).withDensity (f j ∘ p)

def finiteRowWeights (μ : Measure X) (L : Set X) (N : X → ℕ)
    (f : ℕ → X → ℝ≥0∞) : Prop :=
  (∀ j, Measurable (f j)) ∧ (∀ x j, ¬ j < N x → f j x = 0) ∧
    ∀ᵐ x ∂μ.restrict L, ∑' j, f j x = 1

theorem finiteRow_mask_measurable (hN : Measurable N) (j : ℕ) :
    MeasurableSet {x | j < N x} := hN (Set.to_countable {n : ℕ | j < n}).measurableSet

include hp hL hN in
theorem finiteRow_density_base (f : ℕ → X → ℝ≥0∞) (j : ℕ)
    (hf : Measurable (f j)) (hz : ∀ x, ¬ j < N x → f j x = 0) :
    (finiteRowDensityLaw z f j).map p = (μ.restrict L).withDensity (f j) := by
  rw [finiteRowDensityLaw,map_withDensity_pullback _ hp hf,z.marginal,
    inter_comm L,← Measure.restrict_restrict (finiteRow_mask_measurable hN j),← restrict_withDensity
      (finiteRow_mask_measurable hN j)]
  apply Measure.restrict_eq_self_of_ae_mem
  apply ae_iff.mpr
  change (μ.restrict L).withDensity (f j) {x | j < N x}ᶜ = 0
  rw [withDensity_apply _ (finiteRow_mask_measurable hN j).compl]
  exact setLIntegral_eq_zero (finiteRow_mask_measurable hN j).compl (fun x hx => hz x hx)

include hp hL hN in
theorem finiteRow_density_representation (j : ℕ) (u : Measure S) [IsFiniteMeasure u]
    (hu : u ≪ z.row j) :
    ∃ f : X → ℝ≥0∞, Measurable f ∧ (∀ x, ¬ j < N x → f x = 0) ∧
      (z.row j).withDensity (f ∘ p) = u := by
  let r := z.row j
  let a := (u.map p).rnDeriv (μ.restrict L)
  let f := {x | j < N x}.indicator a
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).indicator (finiteRow_mask_measurable hN j)
  have hu' : u.map p ≪ μ.restrict (L ∩ {x | j < N x}) := (hu.map hp).trans (z.marginal j).absolutelyContinuous
  have hu'' : u.map p ≪ μ.restrict L := hu'.trans
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono inter_subset_left le_rfl))
  have hz : (μ.restrict L).withDensity f = u.map p := by
    rw [show f = {x | j < N x}.indicator a from rfl,withDensity_indicator (finiteRow_mask_measurable hN j),
      ← restrict_withDensity (finiteRow_mask_measurable hN j),show a = (u.map p).rnDeriv (μ.restrict L) from rfl,Measure.withDensity_rnDeriv_eq _ _ hu'']
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_iff.mpr
    apply hu'
    change (μ.restrict (L ∩ {x | j < N x})) {x | j < N x}ᶜ = 0
    rw [Measure.restrict_apply (finiteRow_mask_measurable hN j).compl]
    simp [inter_left_comm]
  refine ⟨f,hf,fun x hx => indicator_of_notMem (s := {x | j < N x}) (a := x) hx a,?_⟩
  apply measure_equal_of_trace_map hp r _ _ (z.trace j) (withDensity_absolutelyContinuous _ _) hu
  exact (finiteRow_density_base z hp hL hN (fun _ => f) j hf
    (fun x hx => indicator_of_notMem (s := {x | j < N x}) (a := x) hx a)).trans hz

include hp hL hN in
theorem finiteRow_density_lift (f : ℕ → X → ℝ≥0∞) (hf : finiteRowWeights μ L N f) :
    let v := Measure.sum (finiteRowDensityLaw z f)
    v.map p = μ.restrict L ∧ CountablyGeneratedAC P v := by
  dsimp only
  refine ⟨?_,CountablyGeneratedAC.sum fun j => (z.generated j).trans_ac
    (withDensity_absolutelyContinuous _ _)⟩
  rw [Measure.map_sum hp.aemeasurable]
  have he (j : ℕ) := finiteRow_density_base z hp hL hN f j (hf.1 j) (fun x => hf.2.1 x j)
  simp_rw [he]
  rw [← withDensity_tsum hf.1]
  refine (withDensity_congr_ae ?_).trans (withDensity_one (μ := μ.restrict L))
  filter_upwards [hf.2.2] with x hx
  simpa only [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable),Pi.one_apply] using hx

theorem finiteRow_density_restrict (f : ℕ → X → ℝ≥0∞) (j : ℕ) :
    (Measure.sum (finiteRowDensityLaw z f)).restrict (z.carrier j) = finiteRowDensityLaw z f j := by
  rw [Measure.restrict_sum _ (z.measurableCarrier j)]
  ext1 E hE
  rw [Measure.sum_apply _ hE,tsum_eq_single j]
  · congr 1
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr
      (withDensity_absolutelyContinuous _ _ (z.supported j)))
  · intro k h
    have hn : z.row k (z.carrier j) = 0 :=
      measure_mono_null (fun x hx hC => disjoint_left.mp (z.disjoint (Ne.symm h)) hx hC) (z.supported k)
    rw [finiteRowDensityLaw,Measure.restrict_zero_set (withDensity_absolutelyContinuous _ _ hn),Measure.coe_zero,Pi.zero_apply]

include hp hL hN in
theorem finiteRow_density_all (v : Measure S) [IsFiniteMeasure v]
    (hv : CountablyGeneratedAC P v) (hm : v.map p = μ.restrict L) :
    ∃ f : ℕ → X → ℝ≥0∞, finiteRowWeights μ L N f ∧ Measure.sum (finiteRowDensityLaw z f) = v := by
  choose f hf hfz he using fun j => finiteRow_density_representation z hp hL hN j
    (v.restrict (z.carrier j)) (z.coordinate_ac hv j)
  have hsum : Measure.sum (finiteRowDensityLaw z f) = v := by
    rw [show finiteRowDensityLaw z f = fun j => v.restrict (z.carrier j) from funext he,← z.decompose v hv]
    exact supported_by_base_restriction hp hL hm
  have hbase : Measure.sum (fun j => (μ.restrict L).withDensity (f j)) = μ.restrict L := by
    calc
      _ = Measure.sum (fun j => (finiteRowDensityLaw z f j).map p) :=
        congrArg Measure.sum (funext fun j => (finiteRow_density_base z hp hL hN f j (hf j) (hfz j)).symm)
      _ = v.map p := by rw [← Measure.map_sum hp.aemeasurable,hsum]
      _ = _ := hm
  rw [← withDensity_tsum hf] at hbase
  have hbase' := hbase.trans (withDensity_one (μ := μ.restrict L)).symm
  have htm : Measurable (∑' j, f j) := by
    have heq : (∑' j, f j) = (fun x => ∑' j, f j x) := by
      funext x
      exact Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)
    rw [heq]
    set_option linter.deprecated false in
    exact Measurable.ennreal_tsum hf
  have hae := (withDensity_eq_iff_of_sigmaFinite htm.aemeasurable measurable_one.aemeasurable).mp hbase'
  exact ⟨f,⟨hf,fun x j => hfz j x,hae.mono fun x hx =>
    (Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable) (x := x)).symm.trans hx⟩,hsum⟩

include hp hL hN in
theorem finiteRow_projection (ξ : Measure S) [IsFiniteMeasure ξ] :
    ∃ g : ℕ → X → ℝ≥0∞, (∀ j, Measurable (g j)) ∧ (∀ j,
      finiteRowDensityLaw z g j = (z.row j).withDensity
        ((ξ.restrict (z.carrier j)).rnDeriv (z.row j))) ∧
      IsGreatest {u : Measure S | u ≤ ξ ∧ CountablyGeneratedAC z.row u}
        (Measure.sum (finiteRowDensityLaw z g)) := by
  let w (j : ℕ) := (z.row j).withDensity ((ξ.restrict (z.carrier j)).rnDeriv (z.row j))
  choose g hg hgz he using fun j => finiteRow_density_representation z hp hL hN j (w j)
    (withDensity_absolutelyContinuous _ _)
  have he' : finiteRowDensityLaw z g = w := funext he
  have hξ : Measure.sum w ≤ ξ :=
    finite_measure_disjoint_sums_subordinate w z.carrier z.measurableCarrier z.disjoint
      (fun j => withDensity_absolutelyContinuous _ _ (z.supported j))
      (fun j => (Measure.withDensity_rnDeriv_le _ _).trans Measure.restrict_le_self)
  have hw (j : ℕ) : CountablyGeneratedAC z.row (w j) :=
    (CountablyGeneratedAC.generator z.row j).trans_ac (withDensity_absolutelyContinuous _ _)
  refine ⟨g,hg,he,?_⟩
  rw [he']
  refine ⟨⟨hξ,CountablyGeneratedAC.sum hw⟩,?_⟩
  intro u hu
  have hgen := (z.generatedBand_iff hp hL (fun _ => inter_subset_left) u).mp hu.2
  have huD : u = Measure.sum (fun j => u.restrict (z.carrier j)) :=
    hgen.2.symm.trans (z.decompose u hgen.1)
  conv_lhs => rw [huD]
  apply Measure.le_iff.2
  intro B hB
  rw [Measure.sum_apply _ hB,Measure.sum_apply _ hB]
  exact ENNReal.tsum_le_tsum fun j => by
    let := z.row_finite hp j
    exact (finite_measure_acPart_max (ξ.restrict (z.carrier j)) (z.row j)
      (u.restrict (z.carrier j)) (Measure.restrict_mono subset_rfl hu.1) (z.coordinate_ac hgen.1 j)) B

include hp hL hN in
theorem finiteRow_overlap_formula (ξ : Measure S) [IsFiniteMeasure ξ]
    (f g : ℕ → X → ℝ≥0∞) (hf : finiteRowWeights μ L N f) (hg : ∀ j, Measurable (g j))
    (hξ : ∀ j, finiteRowDensityLaw z g j =
      (z.row j).withDensity ((ξ.restrict (z.carrier j)).rnDeriv (z.row j))) :
    ((Measure.sum (finiteRowDensityLaw z f)) ⊓ ξ) univ =
      ∫⁻ x, ∑' j, min (f j x) (g j x) ∂(μ.restrict L) := by
  let v := Measure.sum (finiteRowDensityLaw z f)
  let w := v ⊓ ξ
  have hv := finiteRow_density_lift z hp hL hN f hf
  have hw := hv.2.mono (inf_le_left : w ≤ v)
  have hm : w.map p ≤ μ.restrict L :=
    (Measure.map_mono (inf_le_left : w ≤ v) hp).trans_eq hv.1
  have hs : w.restrict (p ⁻¹' L) = w := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_iff.mpr
    change w (p ⁻¹' Lᶜ) = 0
    rw [← Measure.map_apply hp hL.compl]
    exact nonpos_iff_eq_zero.mp ((hm Lᶜ).trans (by simp [Measure.restrict_apply hL.compl]))
  have hd := hs.symm.trans (z.decompose w hw)
  change w univ = _
  rw [congrArg (fun r : Measure S => r univ) hd,Measure.sum_apply _ MeasurableSet.univ,
    lintegral_tsum (fun j => ((hf.1 j).min (hg j)).aemeasurable)]
  apply tsum_congr
  intro j
  have hmeas := z.measurableCarrier j
  have hq (j : ℕ) : finiteRowDensityLaw z f j ≤ v := Measure.le_sum _ j
  let := z.row_finite hp j
  let : IsFiniteMeasure v := measure_solidHull_finite hp (hv.1.trans_le Measure.restrict_le_self)
  let : IsFiniteMeasure (finiteRowDensityLaw z f j) := isFiniteMeasure_of_le v (hq j)
  let a (j : ℕ) (x : X) := min (f j x) (g j x)
  have ha : Measurable (a j) := (hf.1 j).min (hg j)
  rw [show w = v ⊓ ξ from rfl,finite_measure_restrict_meet _ _ hmeas,
    show v.restrict (z.carrier j) = finiteRowDensityLaw z f j from finiteRow_density_restrict z f j,
    finite_measure_meet_acPart (ξ.restrict (z.carrier j)) (z.row j)
      (finiteRowDensityLaw z f j) (withDensity_absolutelyContinuous _ _),← hξ j]
  let : IsFiniteMeasure ((z.row j).withDensity (f j ∘ p)) :=
    ‹IsFiniteMeasure (finiteRowDensityLaw z f j)›
  have hh := finite_measure_density_meet (z.row j) ((hf.1 j).comp hp) ((hg j).comp hp)
  change ((z.row j).withDensity (f j ∘ p) ⊓ (z.row j).withDensity (g j ∘ p)) univ = _
  rw [hh]
  change finiteRowDensityLaw z a j univ = _
  rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,
    finiteRow_density_base z hp hL hN a j ha (fun x h => by simp [a,hf.2.1 x j h]),
    withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hFull in
theorem domination_finitePartial_patch {L : Set X} (hL : MeasurableSet L)
    (v : Measure S) (ha : CountablyGeneratedAC P v) (hm : v.map p = μ.restrict L)
    (u : Measure S) (hb : CountablyGeneratedAC P u) (hn : u.map p = μ.restrict Lᶜ) :
    ∃ y, P y = v + u ∧ (P y).restrict (p ⁻¹' L) = v ∧ (P y).restrict (p ⁻¹' Lᶜ) = u := by
  have hmap : (v + u).map p = μ := by
    rw [Measure.map_add _ _ hp,hm,hn,Measure.restrict_add_restrict_compl hL]
  let : IsFiniteMeasure (v + u) := measure_solidHull_finite hp hmap.le
  obtain ⟨y,hy⟩ := hFull _ (ha.add hb) hmap
  have hv : v.restrict (p ⁻¹' L) = v := supported_by_base_restriction hp hL hm
  have hu : u.restrict (p ⁻¹' Lᶜ) = u := supported_by_base_restriction hp hL.compl hn
  have hvc : v.restrict (p ⁻¹' Lᶜ) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    rw [← Measure.map_apply hp hL.compl,hm,Measure.restrict_apply hL.compl]
    simp
  have huc : u.restrict (p ⁻¹' L) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    rw [← Measure.map_apply hp hL,hn,Measure.restrict_apply hL]
    simp
  exact ⟨y,hy,by rw [hy,Measure.restrict_add,hv,huc,add_zero],
    by rw [hy,Measure.restrict_add,hvc,hu,zero_add]⟩

include hp hP in
theorem domination_liftMass (y : Y) : P y univ = μ univ := by
  rw [← hP y,Measure.map_apply hp MeasurableSet.univ,preimage_univ]

/-- The extension's positive signed excess, still in exact nonnegative mass. -/
def dominationExcess (u ξ : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure ξ] : ℝ≥0∞ :=
  (u.toSignedMeasure - ξ.toSignedMeasure).toJordanDecomposition.posPart univ

theorem dominationExcess_eq (u ξ : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure ξ] :
    dominationExcess u ξ = u univ - (u ⊓ ξ) univ := by
  let w := u ⊓ ξ
  let a := u - w
  let b := ξ - w
  have ha : a + w = u := Measure.sub_add_cancel_of_le inf_le_left
  have hb : b + w = ξ := Measure.sub_add_cancel_of_le inf_le_right
  let J : JordanDecomposition S := ⟨a,b,finite_measure_meet_residuals_singular u ξ⟩
  have he : (u.toSignedMeasure - ξ.toSignedMeasure).toJordanDecomposition = J := by
    apply SignedMeasure.toJordanDecomposition_eq
    change _ = a.toSignedMeasure - b.toSignedMeasure
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [← finite_signed_conversion_congr ha,← finite_signed_conversion_congr hb,
      Measure.toSignedMeasure_add _ _,Measure.toSignedMeasure_add _ _]
    ac_rfl
  unfold dominationExcess
  rw [he]
  change a univ = u univ - w univ
  exact (congrArg (fun m : Measure S => m univ) ha).symm ▸
    (by rw [Measure.add_apply,ENNReal.add_sub_cancel_right (measure_ne_top w univ)])

theorem dominationExcess_zero_iff (u ξ : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure ξ] :
    dominationExcess u ξ = 0 ↔ u ≤ ξ := by
  rw [dominationExcess_eq,tsub_eq_zero_iff_le]
  constructor
  · intro h
    have he : u ⊓ ξ = u := Measure.eq_of_le_of_measure_univ_eq inf_le_left
      (le_antisymm ((inf_le_left : u ⊓ ξ ≤ u) univ) h)
    exact he.symm.trans_le inf_le_right
  · intro h
    rw [inf_eq_left.mpr h]

theorem uniformWeights_are_weights {L : Set X} {N : X → ℕ} (hm : Measurable N)
    (hpos : ∀ᵐ x ∂μ.restrict L, 0 < N x) : finiteRowWeights μ L N (finiteUniformWeight N) :=
  ⟨finiteUniformWeight_measurable hm,fun x j h => by simp [finiteUniformWeight,h],
    hpos.mono fun _ hx => finiteUniformWeight_sum hx⟩

theorem uniformFloor_eq {N : X → ℕ} {x : X} (hx : 0 < N x) :
    finiteWeightFloor N (finiteUniformWeight N) x = (N x : ℝ≥0∞)⁻¹ := by
  obtain ⟨i,hi,he⟩ := finiteWeightFloor_min_row (finiteUniformWeight N) hx
  rw [← he,finiteUniformWeight,ite_eq_left hi,min_eq_right]
  exact ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.succ_le_of_lt hx)

theorem finite_min_le_uniform {N : X → ℕ} {f : ℕ → X → ℝ≥0∞} {x : X}
    (hfz : ∀ j, ¬ j < N x → f j x = 0) (hf : ∑' j, f j x = 1) :
    finiteWeightFloor N f x ≤ (N x : ℝ≥0∞)⁻¹ := by
  have hsum : ∑ j ∈ Finset.range (N x), f j x = 1 := (tsum_eq_sum
    (fun j hj => hfz j (by simpa using hj))).symm.trans hf
  have hm : (N x : ℝ≥0∞) * finiteWeightFloor N f x ≤ 1 := by
    rw [← hsum]
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range (N x)) (f := fun _ => finiteWeightFloor N f x)
        fun j hj => finiteWeightFloor_le_row f (Finset.mem_range.mp hj))
  rw [← one_div]
  exact (ENNReal.le_div_iff_mul_le (Or.inr (by simp)) (Or.inl (by simp))).mpr
    (by simpa [mul_comm] using hm)

theorem finite_min_uniform_iff {N : X → ℕ} {f : ℕ → X → ℝ≥0∞} {x : X}
    (hfz : ∀ j, ¬ j < N x → f j x = 0) (hf : ∑' j, f j x = 1) (hx : 0 < N x) :
    finiteWeightFloor N f x = (N x : ℝ≥0∞)⁻¹ ↔ ∀ j, f j x = finiteUniformWeight N j x := by
  constructor
  · intro he j
    by_cases hj : j < N x
    · have hle (i : ℕ) : finiteUniformWeight N i x ≤ f i x := by
        by_cases hi : i < N x
        · rw [finiteUniformWeight,ite_eq_left hi,← he]
          exact finiteWeightFloor_le_row f hi
        · simp [finiteUniformWeight,hi]
      have hs : (∑' i, finiteUniformWeight N i x) = ∑' i, f i x :=
        (finiteUniformWeight_sum hx).trans hf.symm
      have h_eq : ∀ i, finiteUniformWeight N i x = f i x := by
        intro i
        by_contra hn
        have hh : (∑' k, finiteUniformWeight N k x) < ∑' k, f k x :=
          ENNReal.tsum_lt_tsum (by rw [finiteUniformWeight_sum hx]; simp) hle (lt_of_le_of_ne (hle i) hn)
        exact hh.ne hs
      exact (h_eq j).symm
    · simp [hfz j hj,finiteUniformWeight,hj]
  · intro h
    have e : (fun j => f j x) = (fun j => finiteUniformWeight N j x) := funext h
    unfold finiteWeightFloor
    exact show (⨅ j, if j < N x then min 1 ((fun i => f i x) j) else 1) = _ by
      rw [e]
      exact uniformFloor_eq (N := N) hx

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

structure DominationModel (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (L U : Set X) (N : X → ℕ) where
  measurableL : MeasurableSet L
  measurableU : MeasurableSet U
  measurableN : Measurable N
  positiveN : ∀ᵐ x ∂μ.restrict L, 0 < N x
  complements : μ.restrict Lᶜ = μ.restrict U
  simplex : PositiveSimplexNormalForm P p μ L (fun j => L ∩ {x | j < N x})
  diffuseCarrier : ℕ → Set S
  diffuseMeasurable : ∀ i, MeasurableSet (diffuseCarrier i)
  diffuseDisjoint : Pairwise (Function.onFun Disjoint diffuseCarrier)
  diffuseRow : ℕ → Measure S
  diffuseSpec : ∀ i, SupportedBaseRow P p μ U (diffuseCarrier i) (diffuseRow i)

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

def dominationFiniteMass (μ : Measure X) (L : Set X) (N : X → ℕ)
    (g : ℕ → X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, finiteWeightFloor N g x ∂(μ.restrict L)

theorem dominationFiniteMass_le (g : ℕ → X → ℝ≥0∞) :
    dominationFiniteMass μ L N g ≤ μ L := by
  unfold dominationFiniteMass
  calc
    _ ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂(μ.restrict L) :=
      lintegral_mono (finiteWeightFloor_le_one N g)
    _ = _ := by simp

include hp hP in
theorem DominationModel.overlap_lower (ξ : Measure S) [IsFiniteMeasure ξ]
    (g : ℕ → X → ℝ≥0∞) (hg : ∀ j, Measurable (g j))
    (hξ : ∀ j, finiteRowDensityLaw M.simplex g j =
      (M.simplex.row j).withDensity ((ξ.restrict (M.simplex.carrier j)).rnDeriv (M.simplex.row j)))
    (y : Y) : dominationFiniteMass μ L N g ≤ (P y ⊓ ξ) univ := by
  let v := (P y).restrict (p ⁻¹' L)
  have hv : CountablyGeneratedAC P v := (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self
  have hm : v.map p = μ.restrict L := by
    change ((P y).restrict (p ⁻¹' L)).map p = _
    rw [← Measure.restrict_map hp M.measurableL,hP]
  obtain ⟨f,hf,he⟩ := finiteRow_density_all M.simplex hp M.measurableL M.measurableN v hv hm
  calc
    _ ≤ ∫⁻ x, ∑' j, min (f j x) (g j x) ∂(μ.restrict L) :=
      lintegral_mono_ae (hf.2.2.mono fun x h => finiteWeightFloor_overlap f g (hf.2.1 x) h)
    _ = (v ⊓ ξ) univ := (finiteRow_overlap_formula M.simplex hp M.measurableL M.measurableN ξ f g hf hg hξ).symm.trans
      (congrArg (fun v : Measure S => (v ⊓ ξ) univ) he)
    _ ≤ _ := (inf_le_inf Measure.restrict_le_self le_rfl) _

include hp in
theorem DominationModel.liftMinFloor (ξ : Measure S) [IsFiniteMeasure ξ]
    (g : ℕ → X → ℝ≥0∞) (hg : ∀ j, Measurable (g j))
    (hξ : ∀ j, finiteRowDensityLaw M.simplex g j =
      (M.simplex.row j).withDensity ((ξ.restrict (M.simplex.carrier j)).rnDeriv (M.simplex.row j))) :
    ∃ v : Measure S, CountablyGeneratedAC P v ∧ v.map p = μ.restrict L ∧
      (v ⊓ ξ) univ = dominationFiniteMass μ L N g := by
  obtain ⟨s,hs,he⟩ := finiteWeightFloor_selection M.measurableN hg
  let f (j : ℕ) (x : X) : ℝ≥0∞ := if j < N x ∧ j = s x then 1 else 0
  have hf : finiteRowWeights μ L N f := by
    refine ⟨fun j => Measurable.ite ((finiteRow_mask_measurable M.measurableN j).inter
      (measurableSet_eq_fun measurable_const hs)) measurable_const measurable_const,
      fun x j h => by simp [f,h],?_⟩
    filter_upwards [M.positiveN] with x hx
    rw [tsum_eq_single (s x)]
    · simp [f,(he x hx).1]
    · intro j hj
      simp [f,hj]
  let v := Measure.sum (finiteRowDensityLaw M.simplex f)
  have hv := finiteRow_density_lift M.simplex hp M.measurableL M.measurableN f hf
  refine ⟨v,hv.2,hv.1,?_⟩
  change ((Measure.sum (finiteRowDensityLaw M.simplex f)) ⊓ ξ) univ = _
  rw [finiteRow_overlap_formula M.simplex hp M.measurableL M.measurableN ξ f g hf hg hξ]
  apply lintegral_congr_ae
  filter_upwards [M.positiveN] with x hx
  rw [tsum_eq_single (s x)]
  · simpa [f,(he x hx).1] using (he x hx).2
  · intro j hj
    simp [f,hj]

include hp hP hFull in
theorem DominationModel.overlap_exact (ξ : Measure S) [IsFiniteMeasure ξ]
    (g : ℕ → X → ℝ≥0∞) (hg : ∀ j, Measurable (g j))
    (hξ : ∀ j, finiteRowDensityLaw M.simplex g j =
      (M.simplex.row j).withDensity ((ξ.restrict (M.simplex.carrier j)).rnDeriv (M.simplex.row j))) :
    (⨅ y, (P y ⊓ ξ) univ) = dominationFiniteMass μ L N g := by
  obtain ⟨v,hv,hm,hz⟩ := M.liftMinFloor hp ξ g hg hξ
  have hpaste (i : ℕ) : ∃ y, P y = v + M.diffuseRow i ∧ (P y).restrict (p ⁻¹' L) = v ∧
      (P y).restrict (p ⁻¹' Lᶜ) = M.diffuseRow i := by
    have hi := (M.diffuseSpec i).1
    exact domination_finitePartial_patch P hp μ hFull M.measurableL v hv hm (M.diffuseRow i) hi.1
      (hi.2.trans M.complements.symm)
  choose y hy huv huw using hpaste
  let I := ⨅ y, (P y ⊓ ξ) univ
  have hupper (i : ℕ) : I ≤ dominationFiniteMass μ L N g + (M.diffuseRow i ⊓ ξ) univ := by
    apply (iInf_le _ (y i)).trans
    rw [finite_measure_cutOverlap (P (y i)) ξ (hp M.measurableL),huv,← preimage_compl,huw]
    exact add_le_add (((inf_le_inf le_rfl Measure.restrict_le_self) univ).trans_eq hz)
      ((inf_le_inf le_rfl Measure.restrict_le_self) _)
  apply le_antisymm
  · have he := le_iInf hupper
    rw [← ENNReal.add_iInf,finite_measure_inf_overlap_zero _ M.diffuseCarrier M.diffuseMeasurable
      M.diffuseDisjoint (fun i => (M.diffuseSpec i).2),add_zero] at he
    exact he
  · exact le_iInf (M.overlap_lower hp hP ξ g hg hξ)

theorem enreal_sup_excess_from_overlap {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)]
    (m : ℝ≥0∞) (hP : ∀ y, P y univ = m) (ξ : Measure S) [IsFiniteMeasure ξ] :
    (⨆ y, dominationExcess (P y) ξ) = m - ⨅ y, (P y ⊓ ξ) univ := by
  let a (y : Y) := (P y ⊓ ξ) univ
  let b (y : Y) := dominationExcess (P y) ξ
  have ha (y : Y) : a y ≤ m := ((inf_le_left : P y ⊓ ξ ≤ P y) univ).trans_eq (hP y)
  have hh (y : Y) : b y = m - a y := (dominationExcess_eq _ _).trans (by rw [hP])
  apply le_antisymm
  · exact iSup_le (fun y => (hh y).trans_le (tsub_le_tsub_left (iInf_le _ y) m))
  · have he (y : Y) : m ≤ (⨆ y, b y) + a y := by
      calc
        _ = b y + a y := by rw [hh,tsub_add_cancel_of_le (ha y)]
        _ ≤ _ := add_le_add (le_iSup b y) le_rfl
    have hw := le_iInf he
    rw [← ENNReal.add_iInf,add_comm] at hw
    exact tsub_le_iff_right.mpr (by simpa [add_comm] using hw)

include hp hP hFull in
theorem DominationModel.excess_exact (ξ : Measure S) [IsFiniteMeasure ξ]
    (g : ℕ → X → ℝ≥0∞) (hg : ∀ j, Measurable (g j))
    (hξ : ∀ j, finiteRowDensityLaw M.simplex g j =
      (M.simplex.row j).withDensity ((ξ.restrict (M.simplex.carrier j)).rnDeriv (M.simplex.row j))) :
    (⨆ y, dominationExcess (P y) ξ) =
      μ U + ∫⁻ x, (1 - finiteWeightFloor N g x) ∂(μ.restrict L) := by
  rw [enreal_sup_excess_from_overlap (μ univ) (domination_liftMass P hp μ hP) ξ,
    M.overlap_exact hp hP hFull ξ g hg hξ]
  have hTotal : μ L + μ U = μ univ := by
    have h := congrArg (fun v : Measure X => v univ) (Measure.restrict_add_restrict_compl (μ := μ) M.measurableL)
    simpa [M.complements,Measure.restrict_apply MeasurableSet.univ] using h
  let a := dominationFiniteMass μ L N g
  let b := ∫⁻ x, (1 - finiteWeightFloor N g x) ∂(μ.restrict L)
  have hab : a + b = μ L := by
    unfold a b dominationFiniteMass
    rw [← lintegral_add_left (finiteWeightFloor_measurable M.measurableN hg)]
    have he (x : X) : finiteWeightFloor N g x + (1 - finiteWeightFloor N g x) = 1 :=
      add_tsub_cancel_of_le (finiteWeightFloor_le_one N g x)
    simp [he]
  change μ univ - a = μ U + b
  rw [← hTotal,← hab]
  rw [add_assoc]
  exact ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top (measure_ne_top _ _) (dominationFiniteMass_le g)) |>.trans (add_comm _ _)

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

def DominationModel.upperMeasure : Measure S := Measure.sum M.simplex.row

include hp in
theorem DominationModel.upperMeasure_mass :
    M.upperMeasure univ = ∫⁻ x, (N x : ℝ≥0∞) ∂(μ.restrict L) := by
  let m := μ.restrict L
  let A (j : ℕ) := {x | j < N x}
  have hA (j : ℕ) := finiteRow_mask_measurable M.measurableN j
  rw [DominationModel.upperMeasure,Measure.sum_apply _ MeasurableSet.univ]
  calc
    _ = ∑' j, m (A j) := tsum_congr fun j => by
      rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,M.simplex.marginal,
        Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.restrict_apply (hA j),inter_comm]
    _ = ∫⁻ x, ∑' j, (A j).indicator (1 : X → ℝ≥0∞) x ∂m := by
      have hmA (j : ℕ) : Measurable ((A j).indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator (hA j)
      rw [lintegral_tsum (fun j => (hmA j).aemeasurable)]
      apply tsum_congr
      intro j
      rw [lintegral_indicator (hA j)]
      change m (A j) = ∫⁻ _ in A j, (1 : ℝ≥0∞) ∂m
      rw [setLIntegral_const,one_mul]
    _ = _ := lintegral_congr fun x => by
      rw [tsum_eq_sum (s := Finset.range (N x)) (fun j hj =>
        indicator_of_notMem (s := A j) (by exact fun h => hj (Finset.mem_range.mpr h)) _)]
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) (fun j hj => indicator_of_mem
        (s := A j) (Finset.mem_range.mp hj) _)]
      simp

include hp hP hFull in
theorem DominationModel.upperMeasure_below (ξ : Measure S) (hξ : ∀ y, P y ≤ ξ) :
    M.upperMeasure ≤ ξ := by
  apply finite_measure_disjoint_sums_subordinate _ M.simplex.carrier M.simplex.measurableCarrier
    M.simplex.disjoint M.simplex.supported
  intro j
  let A := L ∩ {x | j < N x}
  have hA : MeasurableSet A := M.measurableL.inter (finiteRow_mask_measurable M.measurableN j)
  let ref : Y := Classical.choice ‹Nonempty Y›
  let u := (P ref).restrict (p ⁻¹' Aᶜ)
  have hu : u.map p = μ.restrict Aᶜ := by
    change ((P ref).restrict (p ⁻¹' Aᶜ)).map p = _
    rw [← Measure.restrict_map hp hA.compl,hP]
  obtain ⟨y,hy,-,-⟩ := domination_finitePartial_patch P hp μ hFull hA (M.simplex.row j)
    (M.simplex.generated j) (M.simplex.marginal j) u
    ((CountablyGeneratedAC.generator P ref).mono Measure.restrict_le_self) hu
  have hh : M.simplex.row j + u ≤ ξ := hy ▸ hξ y
  exact (Measure.le_add_right (le_rfl : M.simplex.row j ≤ M.simplex.row j)).trans hh

include hp hP in
theorem DominationModel.upperMeasure_dominates (hU : μ U = 0) (y : Y) :
    P y ≤ M.upperMeasure := by
  have hac : CountablyGeneratedAC P (P y) := CountablyGeneratedAC.generator P y
  have h0 : P y (p ⁻¹' L)ᶜ = 0 := by
    rw [← preimage_compl,← Measure.map_apply hp M.measurableL.compl,hP]
    have h := congrArg (fun v : Measure X => v univ) M.complements
    simpa [Measure.restrict_apply MeasurableSet.univ,hU] using h
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr h0),M.simplex.decompose (P y) hac]
  apply Measure.le_iff.2
  intro E hE
  rw [DominationModel.upperMeasure,Measure.sum_apply _ hE,Measure.sum_apply _ hE]
  exact ENNReal.tsum_le_tsum (fun j => M.simplex.originalDomination y j E)

include hp hP hFull M in
theorem DominationModel.upperMeasure_exact :
    (∃ ξ : Measure S, IsFiniteMeasure ξ ∧ ∀ y, P y ≤ ξ) ↔
      μ U = 0 ∧ (∫⁻ x, (N x : ℝ≥0∞) ∂(μ.restrict L)) < ∞ := by
  constructor
  · rintro ⟨ξ,hfin,hξ⟩
    let := hfin
    obtain ⟨g,hg,hrow,-⟩ := finiteRow_projection M.simplex hp M.measurableL M.measurableN ξ
    have ex := M.excess_exact hp hP hFull ξ g hg hrow
    have hE : (⨆ y, dominationExcess (P y) ξ) = 0 := by
      simp [(dominationExcess_zero_iff (P _) ξ).mpr (hξ _)]
    rw [hE] at ex
    have hU : μ U = 0 := nonpos_iff_eq_zero.mp ((le_add_right le_rfl).trans ex.ge)
    rw [← M.upperMeasure_mass hp]
    exact ⟨hU,((M.upperMeasure_below hp hP hFull ξ hξ) univ).trans_lt (measure_lt_top _ _)⟩
  · rintro ⟨hU,hm⟩
    refine ⟨M.upperMeasure,⟨?_⟩,M.upperMeasure_dominates hp hP hU⟩
    rwa [M.upperMeasure_mass hp]

include hp hP hFull in
theorem DominationModel.upperMeasure_isLeast (hU : μ U = 0)
    (hm : (∫⁻ x, (N x : ℝ≥0∞) ∂(μ.restrict L)) < ∞) :
    IsLeast {ξ : Measure S | IsFiniteMeasure ξ ∧ ∀ y, P y ≤ ξ} M.upperMeasure :=
  ⟨⟨⟨(M.upperMeasure_mass hp).symm ▸ hm⟩,M.upperMeasure_dominates hp hP hU⟩,
    fun _ h => M.upperMeasure_below hp hP hFull _ h.2⟩

def DominationModel.uniformLaw : Measure S :=
  Measure.sum (finiteRowDensityLaw M.simplex (finiteUniformWeight N))

def DominationModel.radius (_M : DominationModel P p μ L U N) : ℝ≥0∞ :=
  μ U + ∫⁻ x, (1 - (N x : ℝ≥0∞)⁻¹) ∂(μ.restrict L)

include hp in
theorem DominationModel.uniformLaw_spec :
    M.uniformLaw.map p = μ.restrict L ∧ CountablyGeneratedAC P M.uniformLaw :=
  finiteRow_density_lift M.simplex hp M.measurableL M.measurableN _
    (uniformWeights_are_weights μ M.measurableN M.positiveN)

include hp hFull in
theorem DominationModel.uniformLaw_hasExtension (i : ℕ) :
    ∃ y, P y = M.uniformLaw + M.diffuseRow i ∧ (P y).restrict (p ⁻¹' L) = M.uniformLaw ∧
      (P y).restrict (p ⁻¹' Lᶜ) = M.diffuseRow i :=
  domination_finitePartial_patch P hp μ hFull M.measurableL M.uniformLaw (M.uniformLaw_spec hp).2
    (M.uniformLaw_spec hp).1 (M.diffuseRow i) (M.diffuseSpec i).1.1
    ((M.diffuseSpec i).1.2.trans M.complements.symm)

include hp hP hFull in
theorem DominationModel.center_exact (y : Y) :
    let s := ⨆ y', dominationExcess (P y') (P y)
    M.radius ≤ s ∧
      (s = M.radius ↔ (P y).restrict (p ⁻¹' L) = M.uniformLaw) := by
  let v := (P y).restrict (p ⁻¹' L)
  have hv : CountablyGeneratedAC P v := (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self
  have hm : v.map p = μ.restrict L := by
    change ((P y).restrict (p ⁻¹' L)).map p = _
    rw [← Measure.restrict_map hp M.measurableL,hP]
  obtain ⟨f,hf,he⟩ := finiteRow_density_all M.simplex hp M.measurableL M.measurableN v hv hm
  have he₀ (j : ℕ) : (P y).restrict (M.simplex.carrier j) = v.restrict (M.simplex.carrier j) := by
    have hj := M.simplex.coordinate_ac (CountablyGeneratedAC.generator P y) j
    have hs : (M.simplex.row j) (p ⁻¹' L)ᶜ = 0 := by
      rw [← preimage_compl,← Measure.map_apply hp M.measurableL.compl,M.simplex.marginal,
        Measure.restrict_apply M.measurableL.compl]
      exact measure_mono_null (fun x hx => hx.1 hx.2.1) (measure_empty (μ := μ))
    have hh := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hj hs))
    change _ = ((P y).restrict (p ⁻¹' L)).restrict (M.simplex.carrier j)
    rw [Measure.restrict_restrict (M.simplex.measurableCarrier j),inter_comm,
      ← Measure.restrict_restrict (hp M.measurableL),hh]
  have hξ (j : ℕ) : finiteRowDensityLaw M.simplex f j = (M.simplex.row j).withDensity
      (((P y).restrict (M.simplex.carrier j)).rnDeriv (M.simplex.row j)) := by
    let := M.simplex.row_finite hp j
    rw [Measure.withDensity_rnDeriv_eq _ _ (M.simplex.coordinate_ac (CountablyGeneratedAC.generator P y) j),
      he₀ j,← he,finiteRow_density_restrict]
  have hEx := enreal_sup_excess_from_overlap (μ univ) (domination_liftMass P hp μ hP) (P y)
  rw [M.overlap_exact hp hP hFull (P y) f hf.1 hξ] at hEx
  have hR : M.radius = μ univ - dominationFiniteMass μ L N (finiteUniformWeight N) := by
    let v' := M.uniformLaw
    have halg (j : ℕ) : finiteRowDensityLaw M.simplex (finiteUniformWeight N) j =
        (M.simplex.row j).withDensity ((v'.restrict (M.simplex.carrier j)).rnDeriv (M.simplex.row j)) := by
      rw [show v'.restrict (M.simplex.carrier j) = finiteRowDensityLaw M.simplex (finiteUniformWeight N) j
        from finiteRow_density_restrict M.simplex _ _]
      let : IsFiniteMeasure v' := measure_solidHull_finite hp
        ((M.uniformLaw_spec hp).1.trans_le Measure.restrict_le_self)
      let : IsFiniteMeasure (finiteRowDensityLaw M.simplex (finiteUniformWeight N) j) :=
        isFiniteMeasure_of_le v' (Measure.le_sum _ j)
      let := M.simplex.row_finite hp j
      let : IsFiniteMeasure ((M.simplex.row j).withDensity (finiteUniformWeight N j ∘ p)) :=
        ‹IsFiniteMeasure (finiteRowDensityLaw M.simplex (finiteUniformWeight N) j)›
      exact (Measure.withDensity_rnDeriv_eq _ _ (withDensity_absolutelyContinuous _ _)).symm
    let : IsFiniteMeasure v' := measure_solidHull_finite hp
      ((M.uniformLaw_spec hp).1.trans_le Measure.restrict_le_self)
    have h₁ := M.excess_exact hp hP hFull v' _ (finiteUniformWeight_measurable M.measurableN) halg
    have h₂ := enreal_sup_excess_from_overlap (μ univ) (domination_liftMass P hp μ hP) v'
    rw [M.overlap_exact hp hP hFull v' _ (finiteUniformWeight_measurable M.measurableN) halg] at h₂
    rw [← h₂,h₁,DominationModel.radius]
    congr 1
    exact (lintegral_congr_ae (M.positiveN.mono fun x hx => by rw [uniformFloor_eq hx])).symm
  change M.radius ≤ _ ∧ (_ = M.radius ↔ v = M.uniformLaw)
  rw [hEx,hR]
  have hle : ∀ᵐ x ∂μ.restrict L, finiteWeightFloor N f x ≤ finiteWeightFloor N (finiteUniformWeight N) x := by
    filter_upwards [hf.2.2,M.positiveN] with x hx hx'
    rw [uniformFloor_eq hx']
    exact finite_min_le_uniform (hf.2.1 x) hx
  have ht : dominationFiniteMass μ L N f ≤ dominationFiniteMass μ L N (finiteUniformWeight N) :=
    lintegral_mono_ae hle
  have hM := dominationFiniteMass_le (μ := μ) (L := L) (N := N) f
  have hM' := dominationFiniteMass_le (μ := μ) (L := L) (N := N) (finiteUniformWeight N)
  refine ⟨tsub_le_tsub_left ht _,?_⟩
  rw [ENNReal.sub_right_inj (measure_ne_top _ _) (hM.trans (measure_mono (subset_univ _)))
    (hM'.trans (measure_mono (subset_univ _)))]
  constructor
  · intro h
    have eq := ae_eq_of_ae_le_of_lintegral_le hle
      (ne_top_of_le_ne_top (measure_ne_top μ L) hM)
      (finiteWeightFloor_measurable M.measurableN
        (finiteUniformWeight_measurable M.measurableN)).aemeasurable h.ge
    have hc : ∀ᵐ x ∂μ.restrict L, ∀ j, f j x = finiteUniformWeight N j x := by
      filter_upwards [eq,hf.2.2,M.positiveN] with x hx hx1 hxN
      rw [uniformFloor_eq hxN] at hx
      exact (finite_min_uniform_iff (hf.2.1 x) hx1 hxN).mp hx
    rw [← he,DominationModel.uniformLaw]
    apply congrArg Measure.sum
    funext j
    apply withDensity_congr_ae
    have hav : ∀ᵐ x ∂(M.simplex.row j).map p, f j x = finiteUniformWeight N j x := by
      rw [M.simplex.marginal j,inter_comm L,← Measure.restrict_restrict (finiteRow_mask_measurable M.measurableN j)]
      exact ae_restrict_of_ae (hc.mono fun x hx => hx j)
    exact ae_of_ae_map hp.aemeasurable hav
  · intro h
    have hc (j : ℕ) : f j =ᵐ[μ.restrict L] finiteUniformWeight N j := by
      have he' := congrArg (fun u : Measure S => (u.restrict (M.simplex.carrier j)).map p)
        (he.trans h)
      change ((Measure.sum (finiteRowDensityLaw M.simplex f)).restrict (M.simplex.carrier j)).map p =
        ((Measure.sum (finiteRowDensityLaw M.simplex (finiteUniformWeight N))).restrict
          (M.simplex.carrier j)).map p at he'
      rw [finiteRow_density_restrict,finiteRow_density_restrict,
        finiteRow_density_base M.simplex hp M.measurableL M.measurableN f j (hf.1 j) (fun x => hf.2.1 x j),
        finiteRow_density_base M.simplex hp M.measurableL M.measurableN _ j
          (finiteUniformWeight_measurable M.measurableN j) (fun x hx => by simp [finiteUniformWeight,hx])] at he'
      exact (withDensity_eq_iff_of_sigmaFinite (hf.1 j).aemeasurable
        (finiteUniformWeight_measurable M.measurableN j).aemeasurable).mp he'
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.2 hc] with x hx
    unfold finiteWeightFloor
    simp [hx]

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

/-- Extended-real version of the actual essential integer rank. -/
def dominationRank (R : ℕ → Set X) (x : X) : ℝ≥0∞ :=
  ∑' j, (R (j+1)).indicator (1 : X → ℝ≥0∞) x

theorem dominationRank_eq_profile {R : ℕ → Set X} (hR : Antitone R) (x : X) :
    dominationRank R x = ENat.toENNReal (profileRank R x) := by
  classical
  by_cases h : ∃ m : ℕ, x ∉ R (m+1)
  · rw [profileRank,dite_eq_left h,ENat.toENNReal_coe,dominationRank]
    have ht (j : ℕ) : x ∈ R (j+1) ↔ j < Nat.find h := by
      constructor
      · intro hj
        by_contra hn
        exact Nat.find_spec h (hR (Nat.succ_le_succ (not_lt.mp hn)) hj)
      · intro hj
        by_contra hn
        exact Nat.find_min h hj hn
    rw [tsum_eq_sum (s := Finset.range (Nat.find h)) (fun j hj =>
      indicator_of_notMem (s := R (j+1)) (fun h' => hj (Finset.mem_range.mpr ((ht j).mp h'))) _)]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) (fun j hj =>
      indicator_of_mem (s := R (j+1)) ((ht j).mpr (Finset.mem_range.mp hj)) _)]
    simp
  · rw [profileRank,dite_eq_right h,ENat.toENNReal_top,dominationRank]
    have ht (j : ℕ) : x ∈ R (j+1) := by by_contra hn; exact h ⟨j,hn⟩
    simp_rw [indicator_of_mem (ht _),Pi.one_apply]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem dominationRank_at_finite {R : ℕ → Set X} (hR : Antitone R) {n : ℕ}
    {x : X} (hx : x ∈ R n \ R (n+1)) : dominationRank R x = n := by
  have ht (j : ℕ) : x ∈ R (j+1) ↔ j < n := by
    constructor
    · intro hj
      by_contra hn
      exact hx.2 (hR (Nat.succ_le_succ (not_lt.mp hn)) hj)
    · exact fun hj => hR (Nat.succ_le_of_lt hj) hx.1
  rw [dominationRank,tsum_eq_sum (s := Finset.range n) (fun j hj =>
    indicator_of_notMem (s := R (j+1)) (fun h' => hj (Finset.mem_range.mpr ((ht j).mp h'))) _)]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) (fun j hj =>
    indicator_of_mem (s := R (j+1)) ((ht j).mpr (Finset.mem_range.mp hj)) _)]
  simp

theorem dominationRank_at_infinite {R : ℕ → Set X} {x : X}
    (hx : x ∈ ⋂ n, R n) : dominationRank R x = ∞ := by
  unfold dominationRank
  simp_rw [indicator_of_mem (mem_iInter.mp hx (_+1)),Pi.one_apply]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem dominationRank_measurable {R : ℕ → Set X} (hR : ∀ j, MeasurableSet (R j)) :
    Measurable (dominationRank R) := by
  unfold dominationRank
  set_option linter.deprecated false in
  exact Measurable.ennreal_tsum (fun j => measurable_one.indicator (hR (j+1)))

private theorem domination_rankOne_conull (P : Y → Measure S) [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X)
    (hP : ∀ y, (P y).map p = μ) {R : Set X}
    (hR : ObservationRankLevel P p μ {C | MeasurableSet C} 1 R) :
    μ Rᶜ = 0 := by
  by_contra hn
  let y : Y := Classical.choice ‹Nonempty Y›
  let ρ := (P y).restrict (p ⁻¹' Rᶜ)
  have hρ : ρ.map p = μ.restrict Rᶜ := by
    rw [show ρ = (P y).restrict (p ⁻¹' Rᶜ) from rfl,← Measure.restrict_map hp hR.1.compl,hP]
  have hObs : RankObservedOn P p μ {C | MeasurableSet C} Rᶜ 1 := by
    refine ⟨Rᶜ,Subset.rfl,hR.1.compl,bot_lt_iff_ne_bot.mpr hn,fun _ => univ,
      fun _ => MeasurableSet.univ,?_,fun _ => ⟨ρ,⟨?_,hρ⟩,?_⟩⟩
    · intro i j hne
      exact (hne (Subsingleton.elim i j)).elim
    · exact (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self
    · simp
  have hh := (hR.2 Rᶜ hR.1.compl).mpr hObs
  rw [compl_inter_self,measure_empty] at hh
  exact (lt_irrefl _ hh)

theorem dominationModel_exists (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ) :
    ∃ R : ℕ → Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ∃ N : X → ℕ, let L := ⋃ n, R n \ R (n+1); let U := ⋂ n, R n
        (∀ x ∈ L, x ∈ R (N x) \ R (N x+1)) ∧ Nonempty (DominationModel P p μ L U N) := by
  obtain ⟨R,hRa,hR,⟨z⟩⟩ := finiteSimplex_positive P hp μ hP hFull
  let L := ⋃ n, R n \ R (n+1)
  let U := ⋂ n, R n
  have hL : MeasurableSet L := MeasurableSet.iUnion fun n => (hR n).1.diff (hR (n+1)).1
  have hU : MeasurableSet U := MeasurableSet.iInter fun n => (hR n).1
  obtain ⟨N,hNm,hN⟩ := measurable_first_nat (E := fun x n => x ∈ R n \ R (n+1))
    (fun n => (hR n).1.diff (hR (n+1)).1)
  have hLN (x : X) (hx : x ∈ L) : x ∈ R (N x) \ R (N x+1) := hN x (mem_iUnion.mp hx)
  have hE (j : ℕ) : L ∩ {x | j < N x} = L ∩ R (j+1) := by
    ext x
    refine and_congr_right fun hx => ⟨fun hj => hRa (Nat.succ_le_of_lt hj) (hLN x hx).1,?_⟩
    intro hu
    by_contra hn
    exact (hLN x hx).2 (hRa (Nat.succ_le_succ (not_lt.mp hn)) hu)
  have hcon : ∀ᵐ x ∂μ, x ∈ R 1 := ae_iff.mpr (domination_rankOne_conull P hp μ hP (hR 1))
  have hpos : ∀ᵐ x ∂μ.restrict L, 0 < N x := (ae_restrict_iff' hL).mpr
    (hcon.mono fun x h1 hLx => Nat.pos_of_ne_zero (fun hn => (hLN x hLx).2 (by simpa [hn] using h1)))
  have hc : μ.restrict Lᶜ = μ.restrict U := by
    apply Measure.restrict_congr_set
    filter_upwards [hcon] with x hx
    have h0 : x ∈ R 0 := hRa (by decide) hx
    have hu : x ∈ L ∨ x ∈ U := by
      have he := rankLevel_finite_or_infinite hRa 0
      have h := show x ∈ _ from h0
      rw [← he,mem_union,mem_inter_iff] at h
      exact h.imp And.left id
    change (x ∈ Lᶜ) = (x ∈ U)
    exact propext ⟨fun h => hu.resolve_left h,fun h h' => disjoint_left.mp rankInfinity_disjoint_finite h' h⟩
  have hinf : EventInfiniteRank P p μ univ U := by
    intro B hB hBm hBp n
    have hbr : 0 < μ (B ∩ R n) := by rwa [inter_eq_left.mpr (fun x hx => mem_iInter.mp (hB hx) n)]
    exact (((hR n).2 B hBm).mp hbr).mono (fun _ h => ⟨h,subset_univ _⟩)
  obtain ⟨C,-,hCm,hCd,ρ,hρ⟩ :=
    infiniteRank_disjoint_rows P hp μ hP hFull MeasurableSet.univ hU hinf
  have zz : PositiveSimplexNormalForm P p μ L (fun j => L ∩ {x | j < N x}) := by
    simpa only [funext hE] using z
  exact ⟨R,hRa,hR,N,hLN,⟨⟨hL,hU,hNm,hpos,hc,zz,C,hCm,hCd,ρ,hρ⟩⟩⟩

theorem dominationModel_integrals {P : Y → Measure S} {p : S → X} {μ : Measure X}
    (R : ℕ → Set X) (hRa : Antitone R) (N : X → ℕ)
    (hN : ∀ x ∈ ⋃ n, R n \ R (n+1), x ∈ R (N x) \ R (N x+1))
    (M : DominationModel P p μ (⋃ n, R n \ R (n+1)) (⋂ n,R n) N) :
    (∫⁻ x, dominationRank R x ∂μ) =
      (∫⁻ x, (N x : ℝ≥0∞) ∂(μ.restrict (⋃ n, R n \ R (n+1)))) +
          (if μ (⋂ n, R n) = 0 then 0 else ∞) ∧
    (∫⁻ x, 1 - (dominationRank R x)⁻¹ ∂μ) = M.radius := by
  let L := ⋃ n, R n \ R (n+1)
  let U := ⋂ n,R n
  have hsplit : μ = μ.restrict L + μ.restrict U :=
    (M.complements ▸ Measure.restrict_add_restrict_compl (μ := μ) M.measurableL).symm
  have hf (x : X) (hx : x ∈ L) : dominationRank R x = N x :=
    dominationRank_at_finite hRa (hN x hx)
  have hu (x : X) (hx : x ∈ U) : dominationRank R x = ∞ := dominationRank_at_infinite hx
  have hadd (f : X → ℝ≥0∞) : (∫⁻ x, f x ∂μ) =
      (∫⁻ x in L, f x ∂μ) + (∫⁻ x in U, f x ∂μ) := by
    nth_rw 1 [hsplit]
    exact lintegral_add_measure _ _ _
  constructor
  · rw [hadd,setLIntegral_congr_fun M.measurableL hf,setLIntegral_congr_fun M.measurableU hu,
      setLIntegral_const]
    congr 1
    by_cases h : μ U = 0
    · simp [show μ (⋂ n,R n) = 0 from h]
    · simp [show μ (⋂ n,R n) ≠ 0 from h]
  · rw [hadd,setLIntegral_congr_fun M.measurableL (g := fun x => 1 - (N x : ℝ≥0∞)⁻¹)
      (fun x hx => by rw [hf x hx]),setLIntegral_congr_fun M.measurableU (g := fun _ => 1)
      (fun x hx => by simp [hu x hx]),setLIntegral_const,one_mul,add_comm]
    rfl

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

theorem finiteWeightFloor_positivePart {N : X → ℕ} (g : ℕ → X → ℝ≥0∞) {x : X}
    (hx : 0 < N x) : (1 - finiteWeightFloor N g x) = 1 - ⨅ (j : Fin (N x)), g j x := by
  have ex := (Finset.range (N x)).exists_min_image (fun j => g j x) ⟨0,Finset.mem_range.mpr hx⟩
  obtain ⟨i,hi,hMin⟩ := ex
  let i' : Fin (N x) := ⟨i,Finset.mem_range.mp hi⟩
  have he : (⨅ j : Fin (N x), g j x) = g i x :=
    le_antisymm (iInf_le _ i') (le_iInf fun j => hMin j (Finset.mem_range.mpr j.isLt))
  have hfloor : finiteWeightFloor N g x = min 1 (g i x) := by
    have hi' : i < N x := Finset.mem_range.mp hi
    refine le_antisymm ((iInf_le _ i).trans_eq (ite_eq_left hi')) (le_iInf ?_)
    intro j
    by_cases hj : j < N x
    · rw [ite_eq_left hj]
      exact min_le_min le_rfl (hMin j (Finset.mem_range.mpr hj))
    · simp [hj]
  rw [hfloor,he,tsub_min]

theorem dominationVariation_eq (u v : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (h : u univ = v univ) :
    ((u.toSignedMeasure - v.toSignedMeasure).totalVariation univ).toReal =
      2 * overlapDistance u v := by
  have ht := finite_signed_diff_TV_add_meet u v
  have hb := measure_ne_top (u ⊓ v) univ
  have hs := measure_ne_top (u.toSignedMeasure - v.toSignedMeasure).totalVariation univ
  have ht' := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_add hs (ENNReal.add_ne_top.mpr ⟨hb,hb⟩),ENNReal.toReal_add hb hb,
    ENNReal.toReal_add (measure_ne_top u univ) (measure_ne_top v univ),← h] at ht'
  unfold overlapDistance
  linarith

theorem dominationExcess_toReal_metric (u v : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (h : u univ = v univ) : (dominationExcess v u).toReal = overlapDistance u v := by
  rw [dominationExcess_eq,ENNReal.toReal_sub_of_le ((inf_le_left : v ⊓ u ≤ v) univ) (measure_ne_top _ _),
    inf_comm,← h,overlapDistance]

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

def liftRadiusAt (P : Y → Measure S) (ν : Measure S) : ℝ :=
  ⨆ y, overlapDistance ν (P y)

include hp hP hFull in
theorem DominationModel.metric_center_exact (y : Y) :
    M.radius.toReal ≤ liftRadiusAt P (P y) ∧
    (liftRadiusAt P (P y) = M.radius.toReal ↔ (P y).restrict (p ⁻¹' L) = M.uniformLaw) := by
  have h := M.center_exact hp hP hFull y
  let r := ⨆ i, dominationExcess (P i) (P y)
  have hfin (i : Y) : dominationExcess (P i) (P y) ≠ ∞ := by
    rw [dominationExcess_eq]
    exact ne_top_of_le_ne_top (measure_ne_top _ _) tsub_le_self
  have hR : r ≠ ∞ := by
    apply ne_top_of_le_ne_top (measure_ne_top μ univ)
    apply iSup_le
    intro i
    rw [dominationExcess_eq,domination_liftMass P hp μ hP]
    exact tsub_le_self
  have hr := ne_top_of_le_ne_top hR h.1
  have he : r.toReal = liftRadiusAt P (P y) := by
    rw [show r = ⨆ i, dominationExcess (P i) (P y) from rfl,ENNReal.toReal_iSup hfin]
    apply congrArg iSup
    funext i
    exact dominationExcess_toReal_metric (P y) (P i)
      ((domination_liftMass P hp μ hP y).trans (domination_liftMass P hp μ hP i).symm)
  rw [← he,ENNReal.toReal_le_toReal hr hR,ENNReal.toReal_eq_toReal_iff' hR hr]
  exact h

include hp hP hFull in
theorem DominationModel.metric_radius_exact :
    (⨅ y, liftRadiusAt P (P y)) = M.radius.toReal := by
  obtain ⟨y,-,hy,-⟩ := M.uniformLaw_hasExtension hp hFull 0
  have h (y : Y) := M.metric_center_exact hp hP hFull y
  exact le_antisymm ((ciInf_le ⟨M.radius.toReal,fun _ ⟨i,hi⟩ => hi ▸ (h i).1⟩ y).trans_eq
    ((h y).2.mpr hy)) (le_ciInf fun i => (h i).1)

include hp hP hFull in
theorem DominationModel.metric_centers_unique :
    (∃! ν : Measure S, ν ∈ range P ∧ liftRadiusAt P ν = M.radius.toReal) ↔ μ U = 0 := by
  obtain ⟨a,ha,hLa,hUa⟩ := M.uniformLaw_hasExtension hp hFull 0
  obtain ⟨b,hb,hLb,hUb⟩ := M.uniformLaw_hasExtension hp hFull 1
  have ca : liftRadiusAt P (P a) = M.radius.toReal :=
    (M.metric_center_exact hp hP hFull a).2.mpr hLa
  have cb : liftRadiusAt P (P b) = M.radius.toReal :=
    (M.metric_center_exact hp hP hFull b).2.mpr hLb
  constructor
  · rintro ⟨ν,_,hu⟩
    have h := (hu (P a) ⟨⟨a,rfl⟩,ca⟩).trans (hu (P b) ⟨⟨b,rfl⟩,cb⟩).symm
    have he : M.diffuseRow 0 = M.diffuseRow 1 := hUa.symm.trans
      ((congrArg (fun v : Measure S => v.restrict (p ⁻¹' Lᶜ)) h).trans hUb)
    have hf : M.diffuseRow 0 univ = μ U := by
      rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,
        (M.diffuseSpec 0).1.2,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    have h0 : M.diffuseRow 0 (M.diffuseCarrier 0) = 0 := by
      rw [he]
      exact measure_mono_null (fun _ hx hy => disjoint_left.mp (M.diffuseDisjoint (by decide : 0 ≠ 1)) hx hy)
        (M.diffuseSpec 1).2
    have hs := (measure_add_measure_compl (μ := M.diffuseRow 0) (M.diffuseMeasurable 0))
    rw [h0,(M.diffuseSpec 0).2,zero_add,hf] at hs
    exact hs.symm
  · intro hU
    refine ⟨P a,⟨⟨a,rfl⟩,ca⟩,?_⟩
    rintro _ ⟨⟨y,rfl⟩,hy⟩
    have hLy := (M.metric_center_exact hp hP hFull y).2.mp hy
    have hz : μ.restrict Lᶜ = 0 := by
      rw [M.complements,Measure.restrict_eq_zero.mpr hU]
    have h0 (z : Y) : (P z).restrict (p ⁻¹' Lᶜ) = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,
        ← Measure.restrict_map hp M.measurableL.compl,hP,hz]
      simp
    calc
      P y = (P y).restrict (p ⁻¹' L) + (P y).restrict (p ⁻¹' Lᶜ) := by
        rw [preimage_compl,Measure.restrict_add_restrict_compl (hp M.measurableL)]
      _ = (P a).restrict (p ⁻¹' L) + (P a).restrict (p ⁻¹' Lᶜ) := by rw [hLy,hLa,h0 y,h0 a]
      _ = P a := by rw [preimage_compl,Measure.restrict_add_restrict_compl (hp M.measurableL)]

include hp hFull in
theorem DominationModel.uniformWithAnyInfinitePart (u : Measure S)
    (hu : CountablyGeneratedAC P u) (hm : u.map p = μ.restrict U) :
    ∃ y, P y = M.uniformLaw + u ∧
      (P y).restrict (p ⁻¹' L) = M.uniformLaw ∧ (P y).restrict (p ⁻¹' Lᶜ) = u :=
  domination_finitePartial_patch P hp μ hFull M.measurableL M.uniformLaw (M.uniformLaw_spec hp).2
    (M.uniformLaw_spec hp).1 u hu (hm.trans M.complements.symm)

omit [Nonempty Y] in
theorem weakCompact_iff_literal_infinite_rank (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ → Set X} (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) :
    IsCompact (range (fun y => physicalWeakRead (P y))) ↔ μ (⋂ n, R n) = 0 := by
  let A : ConcreteSetAlgebra S :=
    ⟨{C | MeasurableSet C},MeasurableSet.empty,fun {_} h => MeasurableSet.compl h,
      fun {_ _} h h' => MeasurableSet.union h h'⟩
  have hA : ∀ C ∈ A.events, MeasurableSet C := fun _ h => h
  have hGen : ‹MeasurableSpace S› = MeasurableSpace.generateFrom (observationGenerators p A.events) := by
    apply le_antisymm
    · exact fun C hC => MeasurableSpace.GenerateMeasurable.basic C (Or.inl hC)
    · apply MeasurableSpace.generateFrom_le
      rintro C (h | ⟨B,hB,rfl⟩)
      · exact h
      · exact hp hB
  obtain ⟨T,-,hT,-,-,-,hK,-,-⟩ := disjointObservations P hp μ hP hFull A hA (Or.inl hGen)
  have hEq (n : ℕ) : R n =ᵐ[μ] T n := by
    filter_upwards [rankLevel_ae_antitone (hR n) (hT n) le_rfl,
      rankLevel_ae_antitone (hT n) (hR n) le_rfl] with x a b
    exact propext ⟨a,b⟩
  have hBoth := ae_all_iff.mpr hEq
  have hei : (⋂ n, R n) =ᵐ[μ] (⋂ n,T n) := hBoth.mono fun x hx =>
    propext (by simp only [mem_iInter,hx])
  rw [measure_congr hei]
  exact hK

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

/-- All three clauses of printed Theorem 11.2.2 (Optimal domination).
The model is produced, not assumed: it has the actual finite-rank
row bands and full disjoint partial rows on the infinite-rank patch. -/
structure OptimalDominationConclusion (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    (p : S → X) (μ : Measure X) (R : ℕ → Set X) (N : X → ℕ)
    (M : DominationModel P p μ (⋃ n, R n \ R (n+1)) (⋂ n,R n) N) : Prop where
  excess : ∀ (ξ : Measure S) [IsFiniteMeasure ξ],
    ∃ g : ℕ → X → ℝ≥0∞, (∀ j, Measurable (g j)) ∧
      (∀ j, finiteRowDensityLaw M.simplex g j = (M.simplex.row j).withDensity
        ((ξ.restrict (M.simplex.carrier j)).rnDeriv (M.simplex.row j))) ∧
      IsGreatest {u : Measure S | u ≤ ξ ∧ CountablyGeneratedAC M.simplex.row u}
        (Measure.sum (finiteRowDensityLaw M.simplex g)) ∧
      (⨆ y, dominationExcess (P y) ξ) =
        μ (⋂ n, R n) + ∫⁻ x in ⋃ n, R n \ R (n+1), 1 - ⨅ (j : Fin (N x)), g j x ∂μ
  upper_exists : (∃ ξ : Measure S, IsFiniteMeasure ξ ∧ ∀ y, P y ≤ ξ) ↔
      (∫⁻ x, dominationRank R x ∂μ) < ∞
  least_upper : (∫⁻ x, dominationRank R x ∂μ) < ∞ →
    IsLeast {ξ : Measure S | IsFiniteMeasure ξ ∧ ∀ y, P y ≤ ξ} M.upperMeasure ∧
      M.upperMeasure univ = ∫⁻ x, dominationRank R x ∂μ
  radius : (⨅ y, liftRadiusAt P (P y)) = (∫⁻ x, 1 - (dominationRank R x)⁻¹ ∂μ).toReal
  centers : ∀ y, (liftRadiusAt P (P y) = ⨅ i, liftRadiusAt P (P i)) ↔
    (P y).restrict (p ⁻¹' (⋃ n, R n \ R (n+1))) = M.uniformLaw
  freeInfinitePart : ∀ u : Measure S, CountablyGeneratedAC P u → u.map p = μ.restrict (⋂ n,R n) →
    ∃ y, P y = M.uniformLaw + u ∧ liftRadiusAt P (P y) = ⨅ i, liftRadiusAt P (P i)
  unique_center_iff_weakly_compact :
    (∃! ν : Measure S, ν ∈ range P ∧ liftRadiusAt P ν = ⨅ i, liftRadiusAt P (P i)) ↔
      IsCompact (range (fun y => physicalWeakRead (P y)))

theorem optimalDomination (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ) :
    ∃ R : ℕ → Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ∃ (N : X → ℕ) (M : DominationModel P p μ (⋃ n, R n \ R (n+1)) (⋂ n,R n) N),
        (∀ x ∈ ⋃ n, R n \ R (n+1), x ∈ R (N x) \ R (N x+1)) ∧
        OptimalDominationConclusion P p μ R N M := by
  obtain ⟨R,hRa,hR,N,hN,⟨M⟩⟩ := dominationModel_exists P hp μ hP hFull
  let L := ⋃ n, R n \ R (n+1)
  let U := ⋂ n,R n
  have hi := dominationModel_integrals R hRa N hN M
  have hF : (∫⁻ x, dominationRank R x ∂μ) < ∞ ↔
      μ U = 0 ∧ (∫⁻ x, (N x : ℝ≥0∞) ∂(μ.restrict L)) < ∞ := by
    rw [hi.1]
    change ((∫⁻ x in L, (N x : ℝ≥0∞) ∂μ) + (if μ U = 0 then 0 else ∞)) < ∞ ↔ _
    by_cases h : μ U = 0 <;> simp [h]
  have hRadius := M.metric_radius_exact hp hP hFull
  refine ⟨R,hRa,hR,N,M,hN,⟨?_,(M.upperMeasure_exact hp hP hFull).trans hF.symm,?_,
    hRadius.trans (congrArg ENNReal.toReal hi.2).symm,?_,?_,?_⟩⟩
  · intro ξ hξ
    obtain ⟨g,hg,hRow,hMax⟩ := finiteRow_projection M.simplex hp M.measurableL M.measurableN ξ
    refine ⟨g,hg,hRow,hMax,?_⟩
    rw [M.excess_exact hp hP hFull ξ g hg hRow]
    congr 1
    exact lintegral_congr_ae (M.positiveN.mono fun _ hx => finiteWeightFloor_positivePart g hx)
  · intro h
    obtain ⟨hU,hk⟩ := hF.mp h
    refine ⟨M.upperMeasure_isLeast hp hP hFull hU hk,?_⟩
    rw [M.upperMeasure_mass hp,hi.1]
    simp [show μ (⋂ n,R n) = 0 from hU]
  · intro y
    rw [hRadius]
    exact (M.metric_center_exact hp hP hFull y).2
  · intro u hu hm
    obtain ⟨y,hy,hL,-⟩ := M.uniformWithAnyInfinitePart hp hFull u hu hm
    exact ⟨y,hy,((M.metric_center_exact hp hP hFull y).2.mpr hL).trans hRadius.symm⟩
  · rw [hRadius,M.metric_centers_unique hp hP hFull]
    exact (weakCompact_iff_literal_infinite_rank P hp μ hP hFull hR).symm

#print axioms finite_measure_acPart_max
#print axioms finiteRow_projection
#print axioms finiteRow_overlap_formula
#print axioms DominationModel.excess_exact
#print axioms DominationModel.upperMeasure_isLeast
#print axioms DominationModel.metric_center_exact
#print axioms DominationModel.metric_centers_unique
#print axioms dominationVariation_eq
#print axioms dominationRank_eq_profile
#print axioms weakCompact_iff_literal_infinite_rank
#print axioms optimalDomination

end
end InvariantsAndUniversality.MeasureGeometry
