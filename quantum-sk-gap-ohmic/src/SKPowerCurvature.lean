module
public import SKPowerDerivatives

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}
variable {z : PowerDraw n}

def sourceSlope (β γ : ℝ) (k : ℕ) (z : PowerDraw n) (ν : Measure (History n)) :=
  powerScale n k γ * ∫ p, tensorSource β (z k) p ∂ν

def sourceBend (β γ : ℝ) (k : ℕ) (z : PowerDraw n) (ν : Measure (History n)) :=
  powerScale n k γ ^ 2 * ∫ p, (tensorSource β (z k) p -
    ∫ q, tensorSource β (z k) q ∂ν)^2 ∂ν

def assLog (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (J : Sample n) (z : PowerDraw n) :=
  Real.log (∫ p, pathWeight β (cavityAmp n) (-(cavityAmp n^2*β^2/4)) X J p *
    Real.exp (commonTilt β γ a z p) ∂freeLoops n Γ β)

theorem split_ass_log (hg : 0 ≤ Γ) (hb : 0 < β) (γ : ℝ) (X : Kern) (J : Sample n)
    (v : Tame (commonTilt β γ a z)) :
    assLog Γ β γ X a J z =
      Real.log (volumeZ Γ β (cavityAmp n) (-(cavityAmp n^2*β^2/4)) X J) +
      Real.log (expoZ (cavityBath Γ β X J) (commonTilt β γ a z)) := by
  have := cavity_prob hg hb X J
  have p := expo_pos (μ:=cavityBath Γ β X J) v
  unfold assLog
  rw [expoZ,cavityBath,bath_integral hg hb] at p ⊢
  rw [Real.log_div (div_ne_zero_iff.mp p.ne').1 (volume_pos hg hb ..).ne',add_sub_cancel]

theorem ass_derivatives (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (J : Sample n)
    (r : Summable (fun j => randomBill j z)) (k : ℕ) (t : ℝ) :
    let B := fun u => commonBath Γ β γ X (Function.update a k u) J z
    HasDerivAt (fun u => assLog Γ β γ X (Function.update a k u) J z)
      (sourceSlope β γ k z (B t)) t ∧
    HasDerivAt (fun u => sourceSlope β γ k z (B u)) (sourceBend β γ k z (B t)) t := by
  have := cavity_prob hg hb X J
  let b := erasePower β γ a z k
  have h := erase_tame hn β γ ha r k
  have c := source_tame β (z k)
  have l (u : ℝ) : commonTilt β γ (Function.update a k u) z =
      fun p => b p + powerScale n k γ * u * tensorSource β (z k) p := by
    simpa only [refreshPower,Function.update_eq_self] using replace_coordinate hn β γ ha r k u (z k)
  have y (u : ℝ) : Tame (commonTilt β γ (Function.update a k u) z) := by
    rw [l]
    exact tame_add h (tame_mul (tame_const _) c)
  have q := line_diff (μ:=cavityBath Γ β X J) h c (powerScale n k γ) t
  dsimp only
  simp only [split_ass_log hg hb γ X J (y _),commonBath,l]
  exact ⟨q.1.const_add _,q.2⟩

-- REPORTS
end SK
end
end
#check SK.split_ass_log
#print axioms SK.split_ass_log
#check SK.ass_derivatives
#print axioms SK.ass_derivatives
