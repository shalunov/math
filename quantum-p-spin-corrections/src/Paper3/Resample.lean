module

public import Paper3.Scalar
@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Paper3.Conc
variable {ι : Type} [DecidableEq ι]
def replaceAt (i : ι) (z : (ι → ℝ) × ℝ) := Function.update z.1 i z.2
theorem replace_meas (i : ι) : Measurable (replaceAt i) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j=i
  · subst j; simp only [replaceAt,Function.update_self]; exact measurable_snd
  · simp only [replaceAt,Function.update_of_ne h]; exact measurable_fst.eval

def coord (f : (ι → ℝ) → ℝ) (c : ℝ) :=
  ∀ i : ι, ∀ x : ι → ℝ, Lip (fun v => f (Function.update x i v)) c
def onlyOn (S : Finset ι) (f : (ι → ℝ) → ℝ) :=
  ∀ x y : ι → ℝ, (∀ i ∈ S, x i = y i) → f x = f y
def avg (i : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) := ∫ y, f (Function.update x i y) ∂normal
theorem avg_only {S : Finset ι} {i : ι} {f : (ι → ℝ) → ℝ}
    (h : onlyOn (insert i S) f) : onlyOn S (avg i f) := by
  intro x y hxy
  apply integral_congr_ae
  apply ae_of_all
  intro t
  apply h
  intro j hj
  by_cases he : j=i
  · subst j; simp
  · rw [Function.update_of_ne he,Function.update_of_ne he]
    exact hxy _ ((mem_insert.mp hj).resolve_left he)

theorem coord_meas {f : (ι → ℝ) → ℝ} (hf : Measurable f) (i : ι) (x : ι → ℝ) :
    Measurable (fun v => f (Function.update x i v)) :=
  (hf.comp (replace_meas i)).comp (measurable_const.prodMk measurable_id)

theorem avg_coord {f : (ι → ℝ) → ℝ} {c : ℝ} (hm : Measurable f) (hc : coord f c) (i : ι) :
    coord (avg i f) c := by
  intro j x u v
  dsimp only [avg]
  have hi z := lip_int (coord_meas hm i z) (hc i z)
  rw [← integral_sub (hi _) (hi _), ← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const (μ:=normal)
    (f:=fun t => f (Function.update (Function.update x j u) i t) -
      f (Function.update (Function.update x j v) i t)) (C:=|c * (u-v)|)
    (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]
      by_cases he : j = i
      · subst j; simp; positivity
      rw [Function.update_comm he,Function.update_comm he]
      exact hc j (Function.update x i t) u v)
  simpa using hb

variable [Fintype ι]
abbrev product (ι : Type) [Fintype ι] := Measure.pi (fun _ : ι => normal)
theorem replace_law (i : ι) :
    ((product ι).prod normal).map (replaceAt i) = product ι := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (replace_meas i) (MeasurableSet.univ_pi hs)]
  let B : ι → Set ℝ := fun j => if j=i then Set.univ else s j
  have hp : replaceAt i ⁻¹' (Set.univ.pi s) = (Set.univ.pi B) ×ˢ s i := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod,replaceAt]
    constructor
    · intro h
      refine ⟨fun j => ?_,by simpa using h i⟩
      by_cases he : j=i
      · simp [B,he]
      · simpa [B,he] using h j
    · rintro ⟨hx,hy⟩ j
      by_cases he : j=i
      · subst j; simpa using hy
      · simpa [B,he] using hx j
  rw [hp,Measure.prod_prod,Measure.pi_pi]
  rw [← prod_erase_mul univ (fun j => normal (B j)) (mem_univ i),
    ← prod_erase_mul univ (fun j => normal (s j)) (mem_univ i)]
  have h0 : normal (B i) = 1 := by simp [B]
  rw [h0,mul_one]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [B,(mem_erase.mp hj).1]

theorem avg_int {f : (ι → ℝ) → ℝ} (hm : Measurable f) (hi : Integrable f (product ι))
    (i : ι) :
    Integrable (avg i f) (product ι) ∧
    (∫ x, avg i f x ∂product ι) = ∫ x, f x ∂product ι := by
  have ht : Integrable (f ∘ replaceAt i) ((product ι).prod normal) := by
    rw [← integrable_map_measure hm.aestronglyMeasurable (replace_meas i).aemeasurable,replace_law]
    exact hi
  refine ⟨ht.integral_prod_left,(integral_prod _ ht).symm.trans ?_⟩
  simp only [Function.comp_apply]
  rw [← integral_map (replace_meas i).aemeasurable hm.aestronglyMeasurable,replace_law]
end Paper3.Conc
