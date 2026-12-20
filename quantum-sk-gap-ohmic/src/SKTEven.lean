module
public import SKTSign

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem bits_spin (p : History n) (t : ℝ) (i : Fin n) :
    SK.s (spinPath (exchangePath p) t) i = -SK.s (spinPath p t) i := by
  cases p with
  | mk x k w =>
    change SK.s (pathAt t (exchangeBit x) k w) i = - SK.s (pathAt t x k w) i
    rw [bits_at]
    cases h : pathAt t x k w i <;> simp [SK.s,exchangeBit,h]

theorem bits_mean (p : History n) (β : ℝ) (i : Fin n) :
    timeMean β i (exchangePath p) = -timeMean β i p := by
  simp only [timeMean,spin,bits_spin,integral_neg]

theorem bits_diag (p : History n) (β : ℝ) : Qblock β (exchangePath p) = Qblock β p := by
  apply Lp.ext
  apply (cross_mem β _ _).coeFn_toLp.trans
  refine EventuallyEq.trans ?_ (cross_mem β p p).coeFn_toLp.symm
  filter_upwards with y
  simp only [crossQ,overlap,bits_spin,neg_mul_neg]

theorem terminal_even (Γ β : ℝ) (X : Kern) (q x : ℝ) :
    terminalLog Γ β X q (-x) = terminalLog Γ β X q x := by
  have j := sampled_integral (exchange_law Γ β 1) (spin_bounded β X q x).1.exp
  simp only [spinExp,bits_mean,bits_diag,neg_sq,mul_neg] at j
  unfold terminalLog expoZ
  simp only [neg_mul]
  exact congrArg Real.log j

theorem reflect_integral (m : Measurable F) (e : ∀ x, F (-x) = F x) (s x : ℝ) :
    (∫ z, F (-x+s*z) ∂gaussianReal 0 1) = ∫ z, F (x+s*z) ∂gaussianReal 0 1 := by
  have j : MeasurePreserving (fun y : ℝ => -y) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.neg,by rw [gaussianReal_map_neg,neg_zero]⟩
  rw [← sampled_integral j (g:=fun z => F (-x+s*z))
    (m.comp (measurable_const.add (measurable_const.mul measurable_id)))]
  simp only [mul_neg,← neg_add,e]

theorem step_even (h : controlledLog C F) (e : ∀ x, F (-x) = F x) (d s x : ℝ) :
    massStep d s F (-x) = massStep d s F x := by
  by_cases b : d = 0
  · subst d; rw [step_mean h,step_mean h,reflect_integral h.1 e]
  apply mul_left_cancel₀ b
  apply Real.exp_injective
  rw [step_mgf h _ _ b,step_mgf h _ _ b]
  exact reflect_integral (F:=fun y => Real.exp (d*F y)) (measurable_const.mul h.1).exp
    (fun y => by rw [e]) s x

theorem tower_even (h : controlledLog C F) (e : ∀ x, F (-x) = F x)
    (a : ∀ i, 0 ≤ w i) (r : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    heatTower w r l F (-x) = heatTower w r l F x := by
  induction l generalizing C F with
  | zero => exact e x
  | succ j ih => exact ih (heat_step_bound h (r j) (a j)) (step_even h e _ _)

theorem backward_even (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (α : Measure ↥Band) (t x : ℝ) :
    backwardHeat Γ β X α t (-x) = backwardHeat Γ β X α t x :=
  iInf_congr fun k => tower_even (w:=slabMass (rescaledLaw t α) k)
    (terminal_controlled hg hb X) (terminal_even _ _ _ _) (fun _ => measureReal_nonneg) _ _ x

theorem backward_unbiased (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (α : Measure ↥Band) (t : ℝ) : deriv (backwardHeat Γ β X α t) 0 = 0 := by
  have j := deriv_comp_neg (backwardHeat Γ β X α t) 0
  simp only [backward_even hg hb,neg_zero] at j
  linarith

-- REPORTS
end SK
end
end
#check SK.bits_spin
#print axioms SK.bits_spin
#check SK.bits_mean
#print axioms SK.bits_mean
#check SK.bits_diag
#print axioms SK.bits_diag
#check SK.terminal_even
#print axioms SK.terminal_even
#check SK.reflect_integral
#print axioms SK.reflect_integral
#check SK.step_even
#print axioms SK.step_even
#check SK.tower_even
#print axioms SK.tower_even
#check SK.backward_even
#print axioms SK.backward_even
#check SK.backward_unbiased
#print axioms SK.backward_unbiased
