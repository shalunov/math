module
public import SKFlipCount

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
variable (d : Cube n → ℝ) (Γ : ℝ) {β s t : ℝ} (x y : Cube n) {W : Window}

def count_afterJump (β s : ℝ) (W : Window) (k : ℕ) (i : Fin n) (u : ℝ) :=
  ∫ w, tiltedRay d Γ β s x y W (k+1) (i,u,w) ∂baseTape n β k

theorem count_jump_slice (h : s ≤ β) (W : Window) (k : ℕ) (i : Fin n) :
    Integrable (fun z : ℝ × Tape n k => tiltedRay d Γ β s x y W (k+1) (i,z))
      ((volume.restrict (Ioo 0 β)).prod (baseTape n β k)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 β)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact tilted_int d Γ h x y W (k+1) (z := fun z : ℝ × Tape n k => (i,z))
    (measurable_const.prodMk measurable_id)

theorem count_jump_guard (W : Window) (k : ℕ) (i : Fin n) (u : ℝ) (h : u ∉ Ioo s β) :
    count_afterJump d Γ x y β s W k i u = 0 := by
  unfold count_afterJump
  simp only [tiltedRay,ray,dyWeight,if_neg (show ¬ (s < u ∧ u < β) from h),
    Complex.ofReal_zero,zero_mul,mul_zero,integral_zero]

theorem count_layer_split (hs : 0 ≤ s) (h : s ≤ β) (W : Window) (k : ℕ) :
    tiltedLayer d Γ β s x y W (k+1) = ∑ i, ∫ u in s..β, count_afterJump d Γ x y β s W k i u := by
  have hf := tilted_int d Γ h x y W (k+1) (μ := baseTape n β (k+1)) (z := id) measurable_id
  unfold tiltedLayer
  rw [baseTape] at hf ⊢
  change (∫ z : Fin n × ℝ × Tape n k, tiltedRay d Γ β s x y W (k+1) z
    ∂(Measure.count.prod ((volume.restrict (Ioo 0 β)).prod (baseTape n β k)))) = _
  refine (integral_prod (μ := Measure.count)
    (ν := (volume.restrict (Ioo 0 β)).prod (baseTape n β k))
    (fun z : Fin n × ℝ × Tape n k => tiltedRay d Γ β s x y W (k+1) z) hf).trans ?_
  rw [integral_count]
  apply sum_congr rfl
  intro i _
  refine (integral_prod _ (count_jump_slice d Γ x y h W k i)).trans ?_
  let f := count_afterJump d Γ x y β s W k i
  have e : f = (Ioo s β).indicator f := by
    funext u
    by_cases hu : u ∈ Ioo s β
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu];exact count_jump_guard d Γ x y W k i _ hu
  change (∫ u in Ioo 0 β, f u) = ∫ u in s..β, f u
  conv_lhs => rw [e,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo hs le_rfl)]
  rw [intervalIntegral.integral_of_le h,Measure.restrict_congr_set Ioo_ae_eq_Ioc]

theorem count_jump_later (W : Window) (k : ℕ) (i : Fin n) {u : ℝ} (st : s ≤ t) (tu : t < u) :
    count_afterJump d Γ x y β s W k i u =
      stay d s t x * count_afterJump d Γ x y β t W k i u := by
  unfold count_afterJump
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  by_cases ub : u < β
  · simp only [tiltedRay,ray,dyWeight,if_pos (And.intro (st.trans_lt tu) ub),
      if_pos (And.intro tu ub),Complex.ofReal_mul,← stay_mul d s t u x]
    ring
  · simp [tiltedRay,ray,dyWeight,ub]

def Flat (Γ : ℝ) (W : Window) (s t g : ℝ) := ∀ v ∈ Ioo s t, Γ * factor W v = g

def count_branch (β s : ℝ) (W : Window) (g : ℝ) (k : ℕ) (i : Fin n) (u : ℝ) :=
  (stay d s u x * g : ℝ) * tiltedLayer d Γ β u (Micro.flip i x) y W k

theorem count_jump_early {g : ℝ} (tb : t ≤ β) (h : Flat Γ W s t g) (k : ℕ) (i : Fin n)
    {u : ℝ} (hu : u ∈ Ioo s t) :
    count_afterJump d Γ x y β s W k i u = count_branch d Γ x y β s W g k i u := by
  unfold count_afterJump count_branch tiltedLayer
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  simp only [tiltedRay,tiltK_succ,ray,dyWeight,if_pos (And.intro hu.1 (hu.2.trans_le tb)),
    finish,observe,←h u hu,Complex.ofReal_mul]
  ring_nf
  rfl

theorem count_jump_int (hs : 0 ≤ s) (h : s ≤ β) (W : Window) (k : ℕ) (i : Fin n) :
    IntervalIntegrable (count_afterJump d Γ x y β s W k i) volume s β := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h, IntegrableOn,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
  exact IntegrableOn.mono_set (s := Ioo s β)
    (t := Ioo 0 β) (count_jump_slice d Γ x y h W k i).integral_prod_left (Ioo_subset_Ioo hs le_rfl)

-- REPORTS
end SK
end
end
#check SK.count_jump_slice
#print axioms SK.count_jump_slice
#check SK.count_jump_guard
#print axioms SK.count_jump_guard
#check SK.count_layer_split
#print axioms SK.count_layer_split
#check SK.count_jump_later
#print axioms SK.count_jump_later
#check SK.count_jump_early
#print axioms SK.count_jump_early
#check SK.count_jump_int
#print axioms SK.count_jump_int
