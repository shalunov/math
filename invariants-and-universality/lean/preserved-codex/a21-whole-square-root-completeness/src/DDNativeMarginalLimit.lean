import DDNativeMarginalLaw
import DDNativeMeanApprox
import DDNativeRowMeasure

noncomputable section
open Function Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native

variable (T : Trees) (e : Tolerances) {n : Nat}

theorem deep_marg_bound (d : Nat) :
    1-2/(Scale.R (n+1):ℝ) ≤
      (Fintype.card (DeepMarginal T e n d):ℝ)/(angleAt T e ((n+1)+d)).q := by
  let r := (1:ℝ)/(Scale.R (n+1):ℝ)
  have hrp : (0:ℝ) < Scale.R (n+1) := by linarith [R_real (n+1)]
  have hlp : (0:ℝ) < DualGauge.copies T e n :=
    by exact_mod_cast (show 0 < DualGauge.copies T e n by have h := enough_turns T e (n:=n); omega)
  have hcopy : 4/(DualGauge.copies T e n:ℝ) ≤ r := by
    unfold r
    apply (div_le_div_iff₀ hlp hrp).mpr
    rw [one_mul]
    exact_mod_cast many_copies T e n
  have hR := trailMass_lower T e (n+1) d
  have hp : 0 ≤ (1:ℝ)/Scale.R ((n+1)+d) := (R_recip ((n+1)+d)).1.le
  have hB : 1-r ≤ trailMass T e (n+1) d := by linarith
  have hB' : 1-r ≤ 1-4/(DualGauge.copies T e n:ℝ) := by linarith
  have hpos : 0 ≤ 1-r := by linarith [(R_recip (n+1)).2]
  have hm := mul_le_mul hB hB' hpos (le_trans hpos hB)
  rw [deep_marginal_mass]
  rw [show (2:ℝ)/(Scale.R (n+1):ℝ) = 2*r by dsimp [r]; ring]
  nlinarith [sq_nonneg r]

theorem marginal_nonempty : Nonempty (Marginal T e n) := by
  let a := angleAt T e n
  have hB : 0 < Twist.blocks n a.q := Nat.mul_pos (Nat.pow_pos (by decide)) a.pos
  have hC : 0 < DualGauge.copies T e n-4 := by have h := enough_turns T e (n:=n); omega
  exact ⟨⟨⟨0,a.pos⟩,⟨0,hB⟩,⟨0,(DualGauge.actual T e n).c.property⟩,⟨0,hC⟩,⟨0,a.pos⟩⟩⟩

variable [MeasurableSpace Letter] [BorelSpace Letter]

theorem empirical_cylinder_mass (j : ∀ k, Row T k) (d K : Nat) (S : Set (TapePair Letter))
    (hK : K ≤ widthAt T e n)
    (hlocal : ∀ x y : TapePair Letter, equalOnRadius K x y → (x ∈ S ↔ y ∈ S)) :
    let k := (n+1)+d
    let p := mean (lowScore T e (n:=n) S)
    |p-((levels T e j k).prod (levels T e j k) : Measure (TapePair Letter)).real S| ≤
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
      (deepMargState T e d (j k) z.1,deepMargState T e d (j k) z.2)
  let g : Y × Y → ℝ := fun z =>
    eventScore S (deepParentObs T e d (j k) z.1,deepParentObs T e d (j k) z.2)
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
      (deepParentObs T e d (j k) (u z.1),deepParentObs T e d (j k) (u z.2))
      (stateTape T e (deepMargState T e d (j k) z.1),stateTape T e (deepMargState T e d (j k) z.2))
      (fun t ht ht' => ⟨deep_marginal_window T e d (j k) z.1 (hh t ht ht').1 (hh t ht ht').2,
        deep_marginal_window T e d (j k) z.2 (hh t ht ht').1 (hh t ht ht').2⟩)
    unfold f g v lowScore eventScore
    rw [propext H]
  have hn := mean_selected_approx f g hv h₁ h₂ h₃ h₄ he
  have hfm : mean f = p :=
    mean_two_draws (deepMargState T e d (j k)) (deepMargState T e d (j k))
      (deep_marginal_law T e d (j k)) (deep_marginal_law T e d (j k)) (lowScore T e S)
  rw [hfm] at hn
  rw [original_product_eval]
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

#print axioms empirical_cylinder_mass
end ToralAbC.Nested.Descent.Shift.Paired
