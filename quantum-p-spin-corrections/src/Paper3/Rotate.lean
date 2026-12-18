module

public import Paper3.Interpolation
@[expose] public section

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace Paper3.Interp
variable {Ω ι : Type} [MeasurableSpace Ω]
variable [Fintype ι] {A : ι → Ω → ℝ}
variable (μ : Measure Ω) [IsFiniteMeasure μ]
variable {κ : Type} [Fintype κ] {H : κ → Ω → ℝ}

theorem integral_join (ν : Measure Ω) [IsFiniteMeasure ν]
    (f : (ι → Ω) → (κ → Ω) → ℝ) :
    (∫ g, f (g ∘ Sum.inl) (g ∘ Sum.inr) ∂Measure.pi (fun _ : ι ⊕ κ => ν)) =
    ∫ z, f z.1 z.2 ∂(Measure.pi (fun _ : ι => ν)).prod (Measure.pi (fun _ : κ => ν)) :=
  (measurePreserving_sumPiEquivProdPi (X:=fun _ : ι ⊕ κ => Ω) (fun _ => ν)).integral_comp'
    (fun z => f z.1 z.2)

def rot (x : ℝ) : ι ⊕ κ → ℝ := Sum.elim (fun _ => Real.sin x) (fun _ => Real.cos x)
def vel (x : ℝ) : ι ⊕ κ → ℝ := Sum.elim (fun _ => Real.cos x) (fun _ => -Real.sin x)
omit [Fintype ι] [Fintype κ] in
theorem rotation : Track (rot (ι:=ι) (κ:=κ)) vel := by
  constructor
  · rintro x (i|i)
    · exact Real.abs_sin_le_one x
    · exact Real.abs_cos_le_one x
  · rintro x (i|i)
    · exact Real.abs_cos_le_one x
    · simpa [vel] using Real.abs_sin_le_one x
  · rintro x (i|i)
    · exact Real.hasDerivAt_sin x
    · exact Real.hasDerivAt_cos x

omit [MeasurableSpace Ω] in
theorem rotate_sign (hc : ∀ w v, ∑ i, A i w*A i v ≤ ∑ j, H j w*H j v)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (Real.pi/2)) (w v : Ω) :
    ∑ i, vel x i*rot x i*(Sum.elim A H i w*Sum.elim A H i v) ≤ 0 := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,Real.pi_pos])
  have ht := Real.cos_nonneg_of_mem_Icc (x:=x) ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
  simp only [Fintype.sum_sum_type,vel,rot,Sum.elim_inl,Sum.elim_inr,← mul_sum,
    neg_mul,sum_neg_distrib,mul_comm (Real.sin x) (Real.cos x),← sub_eq_add_neg,sub_nonpos]
  exact mul_le_mul_of_nonneg_left (hc w v) (mul_nonneg ht hs)

omit [MeasurableSpace Ω] in
theorem join_Y (A : ι → Ω → ℝ) (H : κ → Ω → ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (g : ι ⊕ κ → ℝ) (w : Ω) :
    Y (Sum.elim A H) (Sum.elim a b) g w =
    Y A a (g ∘ Sum.inl) w + Y H b (g ∘ Sum.inr) w := by
  simp only [Y,form,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]

omit [MeasurableSpace Ω] in
theorem Y_zero (A : ι → Ω → ℝ) (g : ι → ℝ) (w : Ω) : Y A (fun _ => 0) g w = 0 := by
  simp [Y,form]

omit [IsFiniteMeasure μ] in
theorem endpoints (A : ι → Ω → ℝ) (H : κ → Ω → ℝ) :
    freeEnergy μ (Sum.elim A H) (rot 0) = freeEnergy μ H (fun _ => 1) ∧
    freeEnergy μ (Sum.elim A H) (rot (Real.pi/2)) = freeEnergy μ A (fun _ => 1) := by
  simp only [freeEnergy,Z,rot,join_Y,Real.sin_zero,Real.cos_zero,Real.sin_pi_div_two,
    Real.cos_pi_div_two,Y_zero,zero_add,add_zero]
  constructor
  · refine (integral_join Conc.normal (ι:=ι) (κ:=κ)
      (fun _ g => Real.log (Z μ (Y H (fun _ => 1) g)))).trans ?_
    rw [integral_fun_snd (fun g => Real.log (Z μ (Y H (fun _ => 1) g)))]
    simp [Conc.product,Z]
  · refine (integral_join Conc.normal (ι:=ι) (κ:=κ)
      (fun g _ => Real.log (Z μ (Y A (fun _ => 1) g)))).trans ?_
    rw [integral_fun_fst (fun g => Real.log (Z μ (Y A (fun _ => 1) g)))]
    simp [Conc.product,Z]

theorem comparison (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i)) (hH : ∀ j, B (H j))
    (hc : ∀ w v, ∑ i, A i w*A i v ≤ ∑ j, H j w*H j v) :
    freeEnergy μ H (fun _ => 1) ≤ freeEnergy μ A (fun _ => 1) := by
  have hb : ∀ i, B (Sum.elim A H i) := Sum.rec hA hH
  rw [← (endpoints μ A H).1,← (endpoints μ A H).2]
  exact free_mono μ hm hb rotation (by positivity) (rotate_sign hc)
end Paper3.Interp
