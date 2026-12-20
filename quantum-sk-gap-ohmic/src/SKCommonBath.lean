module
public import SKCommonLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ γ : ℝ} {a : ℕ → ℝ} {K D : Kern}

def commonBath (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (g : Sample n) (h : PowerDraw n) :=
  reweight (cavityBath Γ β X g) (commonTilt β γ a h)

theorem uniform_cost (hn : 0 < n) {g : PowerDraw n} (m : g ∉ badPowers n)
    (β γ : ℝ) (a : ℕ → ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (p : History n) :
    Summable (fun k => ‖commonTerm β a g p k‖) ∧ |commonTilt β γ a g p| ≤ seriesCap γ g :=
  common_price hn a ha g (Classical.byContradiction fun h => m (Or.inl h)) β γ p

theorem powers_transfer (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2) {r ε : ℝ}
    (p : 0 < r) (b : BondConclusion Γ β ε r K D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      (bondLaw n).real (padBonds ⁻¹' badBath Γ β r K D n) ≤ Real.exp (-(n*c)) ∧
      (powerLaw n).real (badPowers n) ≤ 4 * Real.exp (-(n:ℝ)) ∧
      ∀ J : Bonds n, padBonds J ∉ badBath Γ β r K D n → ∀ g ∉ badPowers n,
        ∀ a : ℕ → ℝ, (∀ k, a k ∈ Set.Icc (1:ℝ) 2) →
        let X := shiftedMark (β^2/4) K D
        let μ := commonBath Γ β γ X a (padBonds J) g
        IsProbabilityMeasure μ ∧ Suppressed β ε r D μ := by
  obtain ⟨c,u,t⟩ := b
  refine ⟨c,u,?_⟩
  filter_upwards [eventually_gt_atTop 0,t,small_powers h p] with n hn v w
  refine ⟨v.1,power_rate hn,fun J j g m a ha => ?_⟩
  let X := shiftedMark (β^2/4) K D
  have := cavity_prob hg hb X (padBonds J)
  have q (y) := (uniform_cost hn m β γ a ha y).2.trans (w g m)
  exact ⟨reweight_prob _ ⟨common_meas β γ a g,_,q⟩,
    (v.2 J j).2.2 _ (common_meas β γ a g) q⟩

theorem common_selected (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ K : Kern, ‖K‖ ≤ r → ∀ D ∈ optimizerSet β (physicalF Γ β) K,
      let X := shiftedMark (β^2/4) K D
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ a : ℕ → ℝ, (∀ k, a k ∈ Set.Icc (1:ℝ) 2) →
        |commonPressure n Γ β γ a X - physicalF Γ β X| < δ) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
        (bondLaw n).real (padBonds ⁻¹' badBath Γ β r K D n) ≤ Real.exp (-(n*c)) ∧
        (powerLaw n).real (badPowers n) ≤ 4 * Real.exp (-(n:ℝ)) ∧
        ∀ J : Bonds n, padBonds J ∉ badBath Γ β r K D n → ∀ g ∉ badPowers n,
          ∀ a : ℕ → ℝ, (∀ k, a k ∈ Set.Icc (1:ℝ) 2) →
          let μ := commonBath Γ β γ X a (padBonds J) g
          IsProbabilityMeasure μ ∧ Suppressed β ε r D μ := by
  obtain ⟨r,p,s⟩ := selected_original hg hb he
  exact ⟨r,p,fun K k D d => ⟨fun _ => common_pressure_limit hg hb h _,
    powers_transfer hg hb h p (s K k D d).2⟩⟩

-- REPORTS
end SK
end
end
#check SK.uniform_cost
#print axioms SK.uniform_cost
#check SK.powers_transfer
#print axioms SK.powers_transfer
#check SK.common_selected
#print axioms SK.common_selected
