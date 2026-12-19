module

public import FrozenShortCore
public import Paper3.Occupation
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace Paper3.FrozenShort

section Moments

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (ν : Measure T) [IsFiniteMeasure ν]
variable (σ : Ω → T → ℝ) (p : ℕ)

abbrev iid : Measure (Fin p → Ω) := Measure.pi (fun _ => μ)
def productSign (r : Fin p → Ω) (t : T) := ∏ i, σ (r i) t
abbrev area : Measure (T × T) := ν.prod ν

def totalMinus (r : Fin p → Ω) := ∫ t, (1 - productSign σ p r t)/2 ∂ν
def singlePower (t : T) := (∫ x, σ x t ∂μ)^p
def pairPower (s t : T) := (∫ x, σ x s * σ x t ∂μ)^p

theorem lifted_meas (hs : Measurable (fun z : Ω × T => σ z.1 z.2)) :
    Measurable (fun z : (Fin p → Ω) × T => productSign σ p z.1 z.2) :=
  Finset.measurable_prod univ fun i _ =>
    hs.comp (f:=fun z : (Fin p → Ω) × T => (z.1 i,z.2))
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

theorem lifted_abs (hb : ∀ x t, |σ x t| ≤ 1) (r : Fin p → Ω) (t : T) :
    |productSign σ p r t| ≤ 1 := by
  rw [productSign,abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hb (r i) t)

private theorem bounded_int {α : Type*} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs] using hb x))

theorem product_single (t : T) :
    (∫ r, productSign σ p r t ∂iid μ p) = singlePower μ σ p t := by
  unfold productSign singlePower iid
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι:=Fin p) (fun x => σ x t) (μ:=μ))

theorem product_pair (s t : T) :
    (∫ r, productSign σ p r s * productSign σ p r t ∂iid μ p) = pairPower μ σ p s t := by
  unfold productSign pairPower iid
  have he (r : Fin p → Ω) : (∏ i, σ (r i) s) * (∏ i, σ (r i) t) =
      ∏ i, σ (r i) s * σ (r i) t := Finset.prod_mul_distrib.symm
  simp_rw [he]
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι:=Fin p) (fun x => σ x s * σ x t) (μ:=μ))

theorem product_time_meas (hs : Measurable (fun z : Ω × T => σ z.1 z.2)) (r : Fin p → Ω) :
    Measurable (productSign σ p r) :=
  (lifted_meas σ p hs).comp (measurable_const.prodMk measurable_id)

theorem product_time_int (hs : Measurable (fun z : Ω × T => σ z.1 z.2))
    (hb : ∀ x t, |σ x t| ≤ 1) (r : Fin p → Ω) :
    Integrable (productSign σ p r) ν :=
  bounded_int ν (product_time_meas σ p hs r) (lifted_abs σ p hb r)

theorem signed_time (hs : Measurable (fun z : Ω × T => σ z.1 z.2))
    (hb : ∀ x t, |σ x t| ≤ 1) (r : Fin p → Ω) :
    (∫ t, productSign σ p r t ∂ν) = ν.real Set.univ - 2*totalMinus ν σ p r := by
  rw [totalMinus,integral_div,integral_sub (integrable_const _) (product_time_int ν σ p hs hb r)]
  simp [integral_const,smul_eq_mul]
  ring

theorem first_moment (hs : Measurable (fun z : Ω × T => σ z.1 z.2))
    (hb : ∀ x t, |σ x t| ≤ 1) :
    (∫ t, singlePower μ σ p t ∂ν) = ∫ r, (ν.real Set.univ - 2*totalMinus ν σ p r) ∂iid μ p := by
  simp_rw [← product_single μ σ p, ← signed_time ν σ p hs hb]
  exact integral_integral_swap
    (bounded_int _ ((lifted_meas σ p hs).comp measurable_swap)
      (fun z : T × (Fin p → Ω) => lifted_abs σ p hb z.2 z.1))

theorem second_moment (hs : Measurable (fun z : Ω × T => σ z.1 z.2))
    (hb : ∀ x t, |σ x t| ≤ 1) :
    (∫ z, pairPower μ σ p z.1 z.2 ∂area ν) =
      ∫ r, (ν.real Set.univ - 2*totalMinus ν σ p r)^2 ∂iid μ p := by
  simp_rw [← product_pair μ σ p, ← signed_time ν σ p hs hb, pow_two,
    ← integral_prod_mul]
  apply integral_integral_swap
  apply bounded_int ((area ν).prod (iid μ p)) (C:=1)
  · exact ((lifted_meas σ p hs).comp (measurable_snd.prodMk measurable_fst.fst)).mul
      ((lifted_meas σ p hs).comp (measurable_snd.prodMk measurable_fst.snd))
  · intro z
    change |productSign σ p z.2 z.1.1 * productSign σ p z.2 z.1.2| ≤ 1
    rw [abs_mul]
    simpa only [one_mul] using
      (mul_le_mul (lifted_abs σ p hb z.2 z.1.1) (lifted_abs σ p hb z.2 z.1.2)
        (abs_nonneg _) zero_le_one)

end Moments

def actualSign (w : Loop) (t : ℝ) : ℝ := if value w t then 1 else -1
theorem actual_sign_meas : Measurable (fun z : Loop × ℝ => actualSign z.1 z.2) :=
  (measurable_of_countable (fun b : Bool => if b then (1:ℝ) else -1)).comp measurable_value
theorem actual_sign_bound (w : Loop) (t : ℝ) : |actualSign w t| ≤ 1 := by
  unfold actualSign
  split <;> norm_num

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.first_moment
#print axioms Paper3.FrozenShort.second_moment
