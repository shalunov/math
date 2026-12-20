module
public import SKTwoSecants

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}
variable {z : PowerDraw n}

def variedLog (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (k : ℕ) (u : ℝ) (z : Combined n) :=
  assLog Γ β γ X (Function.update a k u) z.1 z.2

def variedMean (n : ℕ) (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (k : ℕ) (u : ℝ) :=
  ∫ z, variedLog Γ β γ X a k u z ∂combinedLaw n

theorem vary_box (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (k : ℕ) {t : ℝ}
    (p : t ∈ Set.Icc (1:ℝ) 2) (j : ℕ) : Function.update a k t j ∈ Set.Icc (1:ℝ) 2 := by
  by_cases h : j = k
  · subst j;simpa
  simp [h,ha j]

theorem vary_tame (hn : 0 < n) (β γ : ℝ) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2)
    (r : Summable (fun j => randomBill j z)) (k : ℕ) (x : ℝ) :
    Tame (commonTilt β γ (Function.update a k x) z) := by
  have u := replace_coordinate hn β γ ha r k x (z k)
  simp only [refreshPower,Function.update_eq_self] at u
  rw [u]
  exact tame_add (erase_tame hn β γ ha r k) (tame_mul (tame_const _) (source_tame ..))

theorem power_shift (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (J : Sample n)
    (r : Summable (fun j => randomBill j z)) (k : ℕ) (x y : ℝ) :
    let B := commonBath Γ β γ X (Function.update a k x) J z
    let D := variedLog Γ β γ X a k y (J,z) - variedLog Γ β γ X a k x (J,z)
    Real.log (expoZ B (fun p => ((y-x)*powerScale n k γ)*tensorSource β (z k) p)) = D ∧
      (y-x) * sourceSlope β γ k z B ≤ D := by
  intro B D
  have := cavity_prob hg hb X J
  let V := fun t => commonTilt β γ (Function.update a k t) z
  have v (t) : Tame (V t) := vary_tame hn β γ ha r k t
  let f := fun p => ((y-x)*powerScale n k γ)*tensorSource β (z k) p
  have w : Tame f := tame_mul (tame_const _) (source_tame ..)
  have t (u : ℝ) := replace_coordinate hn β γ ha r k u (z k)
  simp only [refreshPower,Function.update_eq_self] at t
  have b : V y = fun p => V x p + f p := by
    unfold V f
    rw [t y,t x]
    funext p
    ring
  have d : D = Real.log (expoZ (cavityBath Γ β X J) (fun p => V x p + f p)) -
      Real.log (expoZ (cavityBath Γ β X J) (V x)) := by
    unfold D variedLog
    rw [split_ass_log hg hb γ X J (vary_tame hn β γ ha r k y),
      split_ass_log hg hb γ X J (vary_tame hn β γ ha r k x),add_sub_add_left_eq_sub,← b]
  rw [d]
  refine ⟨?_,?_⟩
  · rw [relative_expo (v x) w,add_sub_cancel_left]
    rfl
  apply le_trans _ (expo_shift_lower (v x) w)
  rw [sourceSlope,show B = reweight (cavityBath Γ β X J) (V x) from rfl,
    reweight_int (v x),← mul_assoc]
  unfold f
  rw [expo_cmul,expoE]

-- REPORTS
end SK
end
end
#check SK.vary_box
#print axioms SK.vary_box
#check SK.vary_tame
#print axioms SK.vary_tame
#check SK.power_shift
#print axioms SK.power_shift
