module
public import SKMarks

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
variable (d : Cube n → ℝ) (Γ : ℝ) {β s t : ℝ} (x y : Cube n) {m : Plan n}

def afterJump (β s : ℝ) (m : Plan n) (k : ℕ) (i : Fin n) (u : ℝ) :=
  ∫ w, ray d Γ β s x y m (k+1) (i,u,w) ∂baseTape n β k

theorem jump_slice (h : s ≤ β) (m : Plan n) (k : ℕ) (i : Fin n) :
    Integrable (fun z : ℝ × Tape n k => ray d Γ β s x y m (k+1) (i,z))
      ((volume.restrict (Ioo 0 β)).prod (baseTape n β k)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 β)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact ray_int d Γ h x y m (k+1) (z := fun z : ℝ × Tape n k => (i,z))
    (measurable_const.prodMk measurable_id)

theorem jump_guard (m : Plan n) (k : ℕ) (i : Fin n) (u : ℝ) (h : u ∉ Ioo s β) :
    afterJump d Γ x y β s m k i u = 0 := by
  unfold afterJump
  simp only [ray,dyWeight,if_neg (show ¬ (s < u ∧ u < β) from h),
    Complex.ofReal_zero,zero_mul,integral_zero]

theorem layer_split (hs : 0 ≤ s) (h : s ≤ β) (m : Plan n) (k : ℕ) :
    layer d Γ β s x y m (k+1) = ∑ i, ∫ u in s..β, afterJump d Γ x y β s m k i u := by
  have hf := ray_int d Γ h x y m (k+1) (μ := baseTape n β (k+1)) (z := id) measurable_id
  unfold layer
  rw [baseTape] at hf ⊢
  change (∫ z : Fin n × ℝ × Tape n k, ray d Γ β s x y m (k+1) z
    ∂(Measure.count.prod ((volume.restrict (Ioo 0 β)).prod (baseTape n β k)))) = _
  refine (integral_prod (μ := Measure.count)
    (ν := (volume.restrict (Ioo 0 β)).prod (baseTape n β k))
    (fun z : Fin n × ℝ × Tape n k => ray d Γ β s x y m (k+1) z) hf).trans ?_
  rw [integral_count]
  apply sum_congr rfl
  intro i _
  refine (integral_prod _ (jump_slice d Γ x y h m k i)).trans ?_
  let f := afterJump d Γ x y β s m k i
  have e : f = (Ioo s β).indicator f := by
    funext u
    by_cases hu : u ∈ Ioo s β
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu];exact jump_guard d Γ x y m k i _ hu
  change (∫ u in Ioo 0 β, f u) = ∫ u in s..β, f u
  conv_lhs => rw [e,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo hs le_rfl)]
  rw [intervalIntegral.integral_of_le h,Measure.restrict_congr_set Ioo_ae_eq_Ioc]

theorem jump_later (m : Plan n) (k : ℕ) (i : Fin n) {u : ℝ} (st : s ≤ t) (tu : t < u) :
    afterJump d Γ x y β s m k i u =
      stay d s t x * afterJump d Γ x y β t m k i u := by
  unfold afterJump
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  by_cases ub : u < β
  · simp only [ray,dyWeight,if_pos (And.intro (st.trans_lt tu) ub),
      if_pos (And.intro tu ub),Complex.ofReal_mul,← stay_mul d s t u x]
    ring
  · simp [ray,dyWeight,ub]

def branch (β s : ℝ) (m : Plan n) (k : ℕ) (i : Fin n) (u : ℝ) :=
  (stay d s u x * Γ : ℝ) * layer d Γ β u (Micro.flip i x) y m k

theorem jump_early (h : ordered β t m) (k : ℕ) (i : Fin n) {u : ℝ} (hu : u ∈ Ioo s t) :
    afterJump d Γ x y β s m k i u = branch d Γ x y β s m k i u := by
  unfold afterJump branch layer
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  have e : observe (trajectory x (k+1) (i,u,w)) m =
      observe (trajectory (Micro.flip i x) k w) m := by
    apply observe_eq
    intro a ha
    simp only [trajectory,pathAt,if_neg (not_lt.mpr (hu.2.le.trans (ordered_after h ha)))]
  simp only [ray,dyWeight,if_pos (And.intro hu.1 (hu.2.trans_le (ordered_end h))),
    finish,e,Complex.ofReal_mul,mul_assoc]

theorem jump_int (hs : 0 ≤ s) (h : s ≤ β) (m : Plan n) (k : ℕ) (i : Fin n) :
    IntervalIntegrable (afterJump d Γ x y β s m k i) volume s β := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h, IntegrableOn,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
  exact IntegrableOn.mono_set (s := Ioo s β)
    (t := Ioo 0 β) (jump_slice d Γ x y h m k i).integral_prod_left (Ioo_subset_Ioo hs le_rfl)

-- REPORTS
end SK
end
end
#check SK.jump_slice
#print axioms SK.jump_slice
#check SK.jump_guard
#print axioms SK.jump_guard
#check SK.layer_split
#print axioms SK.layer_split
#check SK.jump_later
#print axioms SK.jump_later
#check SK.jump_early
#print axioms SK.jump_early
#check SK.jump_int
#print axioms SK.jump_int
