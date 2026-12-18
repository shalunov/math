module

public import Paper3.Resample
@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Paper3.Conc
variable {ι : Type} [DecidableEq ι] [Fintype ι]
theorem tensor_step {c : ℝ} {f : (ι → ℝ) → ℝ} (hm : Measurable f) (hc : coord f c)
    (i : ι) (ha : Integrable (fun x => Real.exp (avg i f x)) (product ι)) :
    Integrable (fun x => Real.exp (f x)) (product ι) ∧
    (∫ x, Real.exp (f x) ∂product ι) ≤
      Real.exp (c^2) * ∫ x, Real.exp (avg i f x) ∂product ι := by
  let F := fun z => Real.exp (f (replaceAt i z))
  have me : Measurable F := hm.exp.comp (replace_meas i)
  have hb (x : ι → ℝ) : (∫ v, F (x,v) ∂normal) ≤ Real.exp (c^2)*Real.exp (avg i f x) :=
    scalar_bound (coord_meas hm i x) (hc i x)
  have hn (z) : ‖F z‖ = F z := Real.norm_of_nonneg (Real.exp_pos _).le
  have ht : Integrable F ((product ι).prod normal) := by
    apply (integrable_prod_iff me.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => lip_exp (coord_meas hm i x) (hc i x),?_⟩
    simp only [hn]
    apply (ha.const_mul _).mono' me.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le))]
    exact hb x
  constructor
  · rw [← replace_law i,integrable_map_measure hm.exp.aestronglyMeasurable
      (replace_meas i).aemeasurable]
    exact ht
  · have he := integral_map (μ:=(product ι).prod normal) (replace_meas i).aemeasurable
      hm.exp.aestronglyMeasurable
    rw [replace_law] at he
    refine le_of_eq_of_le (he.trans (integral_prod _ ht)) ?_
    rw [← integral_const_mul]
    exact integral_mono ht.integral_prod_left (ha.const_mul _) hb

theorem tensor {c : ℝ} (S : Finset ι) {f : (ι → ℝ) → ℝ} (hm : Measurable f)
    (hi : Integrable f (product ι)) (hc : coord f c) (hs : onlyOn S f) :
    Integrable (fun x => Real.exp (f x)) (product ι) ∧
    (∫ x, Real.exp (f x) ∂product ι) ≤
      Real.exp (S.card * c^2 + ∫ x, f x ∂product ι) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have he : f = fun _ => f 0 := funext fun x => hs x 0 (by simp)
    rw [he]; simp
  | @insert i S h ih =>
    have ha : Measurable (avg i f) :=
      (hm.comp (replace_meas i)).stronglyMeasurable.integral_prod_right'.measurable
    obtain ⟨ht,he⟩ := avg_int hm hi i
    obtain ⟨hg,hle⟩ := ih ha ht (avg_coord hm hc i) (avg_only hs)
    obtain ⟨hin,hb⟩ := tensor_step hm hc i hg
    refine ⟨hin,hb.trans ((mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq ?_)⟩
    rw [← Real.exp_add,card_insert_of_notMem h,he]
    push_cast; ring_nf

theorem centered {c : ℝ} {f : (ι → ℝ) → ℝ} (hm : Measurable f)
    (hi : Integrable f (product ι)) (hc : coord f c) (s : ℝ) :
    let F := fun x => Real.exp (s * (f x - ∫ y, f y ∂product ι))
    Integrable F (product ι) ∧
    (∫ x, F x ∂product ι) ≤ Real.exp (Fintype.card ι * (s*c)^2) := by
  let a := ∫ y, f y ∂product ι
  let G := fun x => s * (f x - a)
  have hG : coord G (s*c) := by
    intro i x u v
    dsimp only [G]
    rw [← mul_sub,sub_sub_sub_cancel_right,mul_assoc,abs_mul,abs_mul s]
    exact mul_le_mul_of_nonneg_left (hc i x u v) (abs_nonneg _)
  have hi' : Integrable G (product ι) := (hi.sub (integrable_const _)).const_mul _
  have he : (∫ x, G x ∂product ι) = 0 := by
    unfold G
    rw [integral_const_mul,integral_sub hi (integrable_const _)]
    simp [a]
  have h := tensor (f:=G) univ (measurable_const.mul (hm.sub measurable_const)) hi' hG
    (fun x y h => congrArg G (funext fun i => h i (mem_univ _)))
  change Integrable (fun x => Real.exp (G x)) (product ι) ∧
    (∫ x, Real.exp (G x) ∂product ι) ≤ Real.exp (Fintype.card ι * (s*c)^2)
  simpa only [he,add_zero,card_univ] using h
end Paper3.Conc
