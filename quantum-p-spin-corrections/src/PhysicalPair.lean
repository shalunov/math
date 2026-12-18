module

public import PhysicalSlot
@[expose] public section

noncomputable section
open MeasureTheory Finset Filter
namespace Paper3.PhysicalGlue
open Paper3.Labels Paper3.Cut
variable {n : ℕ}
def extractLeft {q k : Profile n} (a : Allocations q k) (w : Slots q → ℝ) :
    OpenSlots k → ℝ := fun j => w (slotSplit a (Sum.inl j))
def extractRight {q k : Profile n} (a : Allocations q k) (L : ℝ) (w : Slots q → ℝ) :
    OpenSlots (fun i => 2*q i-k i) → ℝ := fun j => w (slotSplit a (Sum.inr j)) - L

def mergeProfileClocks {q k : Profile n} (a : Allocations q k) (L : ℝ)
    (z : (OpenSlots k → ℝ) × (OpenSlots (fun i => 2*q i-k i) → ℝ)) : Slots q → ℝ :=
  (MeasurableEquiv.piCongrLeft (fun _ : Slots q => ℝ) (slotSplit a)) (clockJoin L z.1 z.2)

theorem extractLeft_merge {q k : Profile n} (a : Allocations q k) (L : ℝ)
    (z : (OpenSlots k → ℝ) × (OpenSlots (fun i => 2*q i-k i) → ℝ)) :
    extractLeft a (mergeProfileClocks a L z) = z.1 := by
  funext j
  unfold extractLeft mergeProfileClocks
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem extractRight_merge {q k : Profile n} (a : Allocations q k) (L : ℝ)
    (z : (OpenSlots k → ℝ) × (OpenSlots (fun i => 2*q i-k i) → ℝ)) :
    extractRight a L (mergeProfileClocks a L z) = z.2 := by
  funext j
  unfold extractRight mergeProfileClocks
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  change L+z.2 j-L = z.2 j
  ring

theorem joined_profile_law {q k : Profile n} (a : Allocations q k) {L R : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) :
    MeasurePreserving (mergeProfileClocks a L)
      ((Latest.rect (OpenSlots k) L).prod (Latest.rect (OpenSlots (fun i => 2*q i-k i)) R))
      ((Latest.rect (Slots q) (L+R)).restrict (closedPatternBox L R (asPattern a))) :=
  (siteSplit_measure a hL hR).comp (shift_rect_law L R)

theorem original_work_merge {q k : Profile n} (a : Allocations q k) (V : Spin n → ℝ)
    (x : Spin n) (L R : ℝ)
    (z : (OpenSlots k → ℝ) × (OpenSlots (fun i => 2*q i-k i) → ℝ)) :
    actionV (L+R) V (pack x q (nest q (mergeProfileClocks a L z))) =
    work V (Sum.elim (fun j : OpenSlots k => j.1) (fun j : OpenSlots (fun i => 2*q i-k i) => j.1))
      x (L+R) (clockJoin L z.1 z.2) := by
  have hu : mergeProfileClocks a L z ∘ slotSplit a = clockJoin L z.1 z.2 := by
    funext j
    simp only [Function.comp_apply,mergeProfileClocks,MeasurableEquiv.piCongrLeft_apply_apply]
  let v := mergeProfileClocks a L z
  change actionV (L+R) V (pack x q (nest q v)) = _
  have hw : actionV (L+R) V (pack x q (nest q v)) = work V (fun j : Slots q => j.1) x (L+R) v := by
    unfold actionV work
    simp_rw [actual_pack_state]
  rw [hw,← work_relabel (slotSplit a),slotSplit_labels,hu]

def cellWithLocalTests {q k : Profile n} (a : Allocations q k) (L R : ℝ) (V : Spin n → ℝ)
    (x : Spin n) (A : Set (OpenSlots k → ℝ)) (B : Set (OpenSlots (fun i => 2*q i-k i) → ℝ)) :=
  ∫ w in closedPatternBox L R (asPattern a),
    A.indicator (fun _ => (1:ℝ)) (extractLeft a w) *
      B.indicator (fun _ => (1:ℝ)) (extractRight a L w) *
        Real.exp (actionV (L+R) V (pack x q (nest q w))) ∂Latest.rect (Slots q) (L+R)

theorem profile_cell_factors {q k : Profile n} (a : Allocations q k) (V : Spin n → ℝ)
    (x : Spin n) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    {A : Set (OpenSlots k → ℝ)} {B : Set (OpenSlots (fun i => 2*q i-k i) → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cellWithLocalTests a L R V x A B =
      (∫ u in A, Real.exp (work V (fun j : OpenSlots k => j.1) x L u) ∂Latest.rect _ L) *
      (∫ v in B, Real.exp (work V (fun j : OpenSlots (fun i => 2*q i-k i) => j.1)
        (finalSpin (fun j : OpenSlots k => j.1) x) R v) ∂Latest.rect _ R) := by
  let F (w : Slots q → ℝ) :=
    A.indicator (fun _ => (1:ℝ)) (extractLeft a w) *
      B.indicator (fun _ => (1:ℝ)) (extractRight a L w) *
        Real.exp (actionV (L+R) V (pack x q (nest q w)))
  have ha : Measurable (extractLeft a) := by unfold extractLeft; exact measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hb : Measurable (extractRight a L) := by unfold extractRight; exact measurable_pi_lambda _ fun _ => (measurable_pi_apply _).sub_const _
  have hF : Measurable F :=
    (((measurable_const.indicator hA).comp ha).mul ((measurable_const.indicator hB).comp hb)).mul
      ((measurable_actionV V _).exp.comp ((pack_meas _ _).comp (nest_meas _)))
  have hp := joined_profile_law a hL hR
  change (∫ w, F w ∂(Latest.rect (Slots q) (L+R)).restrict (closedPatternBox L R (asPattern a))) = _
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable]
  simp_rw [F,extractLeft_merge,extractRight_merge,original_work_merge]
  exact masked_cut_integral V 0 _ _ x hL hR A B hA hB

/-- Exact finite grouped cell identity. Multiplying by Γ^(total)/2^n gives the physical
    normalized two-block summand; neither local profile is constrained to even counts. -/
theorem grouped_profile_cell {q k : Profile n} (hk : ∀ i, k i ≤ 2*q i)
    (V : Spin n → ℝ) (x : Spin n) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    {A : Set (OpenSlots k → ℝ)} {B : Set (OpenSlots (fun i => 2*q i-k i) → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∑ a : Allocations q k, cellWithLocalTests a L R V x A B) / symmetryFactor q =
      ((∏ i, ((k i).factorial:ℝ))*(∏ i, ((2*q i-k i).factorial:ℝ)))⁻¹ *
      ((∫ u in A, Real.exp (work V (fun j : OpenSlots k => j.1) x L u) ∂Latest.rect _ L) *
      (∫ v in B, Real.exp (work V (fun j : OpenSlots (fun i => 2*q i-k i) => j.1)
        (finalSpin (fun j : OpenSlots k => j.1) x) R v) ∂Latest.rect _ R)) := by
  simp_rw [profile_cell_factors _ V x hL hR hA hB]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_right_comm,allocation_weight q k hk]

#print axioms joined_profile_law
#print axioms original_work_merge
#print axioms profile_cell_factors
#print axioms grouped_profile_cell
end Paper3.PhysicalGlue

