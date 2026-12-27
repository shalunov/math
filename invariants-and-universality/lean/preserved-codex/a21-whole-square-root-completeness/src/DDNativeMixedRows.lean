import DDNativeMarginalLimit
import DDNativeVarianceLimit

noncomputable section
open Function Set MeasureTheory Filter Topology
open scoped ENNReal symmDiff Classical
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native

variable (T : Trees) (e : Tolerances) {n : Nat}
variable [MeasurableSpace Letter] [BorelSpace Letter]

theorem original_two_product_eval (j j' : ∀ n, Row T n) (k : Nat) (S : Set (TapePair Letter)) :
    ((levels T e j k).prod (levels T e j' k) : Measure (TapePair Letter)).real S =
      mean (fun z : Fin (angleAt T e k).q × Fin (angleAt T e k).q =>
        eventScore S (stageTape T e k (j k) z.1,stageTape T e k (j' k) z.2)) := by
  rw [ProbabilityMeasure.toMeasure_prod,original_stage_uniform,original_stage_uniform,uniform_product_eval]
  rfl

theorem empirical_two_cylinder_mass (j j' : ∀ k, Row T k) (d K : Nat) (S : Set (TapePair Letter))
    (hK : K ≤ widthAt T e n)
    (hlocal : ∀ x y : TapePair Letter, equalOnRadius K x y → (x ∈ S ↔ y ∈ S)) :
    let k := (n+1)+d
    let p := mean (lowScore T e (n:=n) S)
    |p-((levels T e j k).prod (levels T e j' k) : Measure (TapePair Letter)).real S| ≤
      4/(Scale.R (n+1):ℝ) := by
  intro k p
  let X := DeepMarginal T e n d
  let Y := DeeperRowIx T e n d
  let : Nonempty (Marginal T e n) := marginal_nonempty T e
  let : Nonempty (CopyTrail T e (n+1) d) := copyTrail_nonempty T e (n+1) d
  let : Nonempty X := inferInstance
  let : Nonempty Y := ⟨deepMargTick T e d (Classical.choice inferInstance)⟩
  let u : X → Y := deepMargTick T e d
  let f : X × X → ℝ := fun z => lowScore T e S
      (deepMargState T e d (j k) z.1,deepMargState T e d (j' k) z.2)
  let g : Y × Y → ℝ := fun z =>
    eventScore S (deepParentObs T e d (j k) z.1,deepParentObs T e d (j' k) z.2)
  let v : X × X → Y × Y := fun z => (u z.1,u z.2)
  have hv : Injective v := by
    intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (deepMargTick_injective T e d h₁) (deepMargTick_injective T e d h₂)
  have h₁ : ∀ x, 0 ≤ f x := by intro x; unfold f lowScore eventScore; split <;> norm_num
  have h₂ : ∀ x, f x ≤ 1 := by intro x; unfold f lowScore eventScore; split <;> norm_num
  have h₃ : ∀ y, 0 ≤ g y := by intro y; unfold g eventScore; split <;> norm_num
  have h₄ : ∀ y, g y ≤ 1 := by intro y; unfold g eventScore; split <;> norm_num
  have he (z : X × X) : f z = g (v z) := by
    have hh (t : Int) (ht : -(K:Int) ≤ t) (ht' : t ≤ K) :
        -(widthAt T e n:Int) ≤ t ∧ t ≤ widthAt T e n := by
      have hkk : (K:Int) ≤ widthAt T e n := by exact_mod_cast hK
      omega
    have H := hlocal
      (deepParentObs T e d (j k) (u z.1),deepParentObs T e d (j' k) (u z.2))
      (stateTape T e (deepMargState T e d (j k) z.1),stateTape T e (deepMargState T e d (j' k) z.2))
      (fun t ht ht' => ⟨deep_marginal_window T e d (j k) z.1 (hh t ht ht').1 (hh t ht ht').2,
        deep_marginal_window T e d (j' k) z.2 (hh t ht ht').1 (hh t ht ht').2⟩)
    unfold f g v lowScore eventScore
    rw [propext H]
  have hn := mean_selected_approx f g hv h₁ h₂ h₃ h₄ he
  have hfm : mean f = p :=
    mean_two_draws (deepMargState T e d (j k)) (deepMargState T e d (j' k))
      (deep_marginal_law T e d (j k)) (deep_marginal_law T e d (j' k)) (lowScore T e S)
  rw [hfm] at hn
  rw [original_two_product_eval]
  change |p-mean g| ≤ _
  apply hn.trans
  have hY : Fintype.card Y = (angleAt T e k).q := Fintype.card_fin _
  simp only [Fintype.card_prod,hY,Nat.cast_mul]
  let m := (Fintype.card X:ℝ)/(angleAt T e k).q
  rw [←div_mul_div_comm]
  change 1-m*m ≤ _
  have h := deep_marg_bound T e (n:=n) d
  have hh : (2:ℝ)*(1-2/(Scale.R (n+1):ℝ)) ≤ 2*m :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  rw [show (4:ℝ)/(Scale.R (n+1):ℝ) = 2*(2/(Scale.R (n+1):ℝ)) by ring]
  nlinarith [sq_nonneg (1-m)]

theorem measured_two_deep_variance (j j' : ∀ n, Row T n) (n d : Nat)
    (S : Set (TapePair Letter)) (K : Nat) (hK : K ≤ widthAt T e n)
    (hlocal : ∀ x y : TapePair Letter, equalOnRadius K x y → (x ∈ S ↔ y ∈ S)) :
    let k := n+1+d
    let J := countCols T e n * DualGauge.copies T e n * widthAt T e n
    let p := mean (lowScore T e (n:=n) S)
    2*p*(1-p) ≤ 64 * ((levels T e j k).prod (levels T e j' k) : Measure (TapePair Letter)).real
      (S ∆ ((pairStep^[J]) ⁻¹' S)) := by
  intro k J p
  rw [original_two_product_eval]
  have h := deep_two_row_variance T e d (j k) (j' k) S K hK hlocal
  convert h using 2
  apply congrArg mean
  funext z
  rw [score_shift_disagreement,pairStep_iterate_eval,iterates_stage,iterates_stage]
  rfl

#print axioms empirical_two_cylinder_mass
#print axioms measured_two_deep_variance
end ToralAbC.Nested.Descent.Shift.Paired
