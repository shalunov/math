module

public import Paper3.Differentiate
@[expose] public section

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace Paper3.Interp
variable {Ω ι : Type} [MeasurableSpace Ω]
variable [Fintype ι] {A : ι → Ω → ℝ}
def form (A : ι → Ω → ℝ) (a b g : ι → ℝ) (w : Ω) :=
  ∑ i, ((a i*g i)*A i w - b i*(A i w*A i w))
def Y (A : ι → Ω → ℝ) (c g : ι → ℝ) := form A c (fun i => c i*c i/2) g
def slope (A : ι → Ω → ℝ) (c d g : ι → ℝ) := form A d (fun i => d i*c i) g

theorem form_B (hA : ∀ i, B (A i)) (a b g : ι → ℝ) : B (form A a b g) :=
  B.sum (F:=fun i w => (a i*g i)*A i w - b i*(A i w*A i w)) fun i =>
    ((hA i).cm _).sub (((hA i).mul (hA i)).cm _)
theorem Y_B (hA : ∀ i, B (A i)) (c g : ι → ℝ) : B (Y A c g) := form_B hA _ _ _
theorem form_meas (hA : ∀ i, B (A i)) (a b : ι → ℝ) :
    Measurable (fun z : (ι → ℝ) × Ω => form A a b z.1 z.2) := by
  unfold form
  apply Finset.measurable_sum
  intro i _
  have h : Measurable (fun z : (ι → ℝ) × Ω => A i z.2) := (hA i).meas.comp measurable_snd
  exact ((measurable_const.mul measurable_fst.eval).mul h).sub (measurable_const.mul (h.mul h))

def guard (k g : ι → ℝ) := ∑ i, (|g i| * k i + k i*k i)
theorem guard_nn {k : ι → ℝ} (hk : ∀ i, 0 ≤ k i) (g : ι → ℝ) :
    0 ≤ guard k g := sum_nonneg fun i _ => add_nonneg
      (mul_nonneg (abs_nonneg _) (hk i)) (mul_self_nonneg _)
theorem guard_int (k : ι → ℝ) : Integrable (guard k) (Conc.product ι) :=
  integrable_finsetSum _ fun i _ => ((Conc.eval_abs_int i).mul_const (k i)).add (integrable_const _)

omit [MeasurableSpace Ω] in
theorem form_bd {k : ι → ℝ} (hk : ∀ i w, |A i w| ≤ k i) {a b : ι → ℝ}
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) (g : ι → ℝ) (w : Ω) :
    |form A a b g w| ≤ guard k g := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  have hn := (abs_nonneg _).trans (hk i w)
  apply (abs_sub _ _).trans
  simp only [abs_mul]
  apply add_le_add
  · exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (ha i)) (hk i w)
      (abs_nonneg _) (abs_nonneg _)
  · exact (mul_le_of_le_one_left (by positivity) (hb i)).trans
      (mul_le_mul (hk i w) (hk i w) (abs_nonneg _) hn)

theorem product_bd {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
omit [MeasurableSpace Ω] in
theorem Y_bd {k : ι → ℝ} (hk : ∀ i w, |A i w| ≤ k i) {c : ι → ℝ}
    (hc : ∀ i, |c i| ≤ 1) (g : ι → ℝ) (w : Ω) :
    |Y A c g w| ≤ guard k g := by
  apply form_bd hk hc
  intro i
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [product_bd (hc i) (hc i)]
omit [MeasurableSpace Ω] in
theorem slope_bd {k : ι → ℝ} (hk : ∀ i w, |A i w| ≤ k i) {c d : ι → ℝ}
    (hc : ∀ i, |c i| ≤ 1) (hd : ∀ i, |d i| ≤ 1) (g : ι → ℝ) (w : Ω) :
    |slope A c d g w| ≤ guard k g := form_bd hk hd (fun i => product_bd (hd i) (hc i)) _ _

structure Track (c d : ℝ → ι → ℝ) : Prop where
  bd : ∀ u i, |c u i| ≤ 1
  db : ∀ u i, |d u i| ≤ 1
  diff : ∀ u i, HasDerivAt (fun v => c v i) (d u i) u

theorem track_reg (hA : ∀ i, B (A i)) {c d : ℝ → ι → ℝ} (h : Track c d) (g : ι → ℝ) :
    Regular (fun u => Y A (c u) g) (fun u => slope A (c u) (d u) g) := by
  refine ⟨fun _ => Y_B hA _ _,fun _ => form_B hA _ _ _,?_,?_⟩
  · intro u w
    unfold Y slope form
    apply HasDerivAt.fun_sum
    intro i _
    have hi := h.diff u i
    have he := ((hi.mul_const (g i)).mul_const (A i w)).sub
      (((hi.mul hi).div_const 2).mul_const (A i w * A i w))
    convert he using 1 <;> first | rfl | ring
  · intro u
    choose k hn hk using fun i => (hA i).bd
    exact ⟨guard k g,guard_nn hn _,Eventually.of_forall fun v w =>
      ⟨Y_bd hk (h.bd v) _ _,slope_bd hk (h.bd v) (h.db v) _ _⟩⟩

omit [MeasurableSpace Ω] in
theorem Y_update [DecidableEq ι] (A : ι → Ω → ℝ) (c g : ι → ℝ) (i : ι) (x : ℝ) (w : Ω) :
    Y A c (Function.update g i x) w =
    Y A c (Function.update g i 0) w - (-x)*(c i*A i w) := by
  rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
  unfold Y form
  rw [← sum_sub_distrib,sum_eq_single i]
  · rw [Function.update_self,Function.update_self]; ring
  · intro j _ hj; simp [Function.update_of_ne hj]
  · simp
end Paper3.Interp
