module
public import SKScalarWitness

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

variable {K D : Kern} {e r : ℝ}

theorem draw_tame (hn : 0 < n) (β γ : ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2)
    {z : PowerDraw n} (w : z ∉ badPowers n) : Tame (commonTilt β γ a z) :=
  ⟨common_meas β γ a z,_,fun p => (uniform_cost hn w β γ a ha p).2⟩

theorem drawn_bath (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (p : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ K : Kern, ‖K‖ ≤ r → ∀ D ∈ optimizerSet β (physicalF Γ β) K,
      let X := shiftedMark (β^2/4) K D
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop, 0 < n ∧ ∃ (a : ℕ → ℝ) (z : PowerDraw n),
        (∀ k, a k ∈ Set.Icc (1:ℝ) 2) ∧ z ∉ badPowers n ∧
        fixedGain Γ β X (commonTilt β γ a z) < physicalF Γ β X + e ∧
        (bondLaw n).real (padBonds ⁻¹' badBath Γ β r K D n) ≤ Real.exp (-(n*c)) ∧
        ∀ J : Bonds n, padBonds J ∉ badBath Γ β r K D n →
          let μ := commonBath Γ β γ X a (padBonds J) z
          IsProbabilityMeasure μ ∧ Suppressed β e r D μ := by
  obtain ⟨r,q,s⟩ := common_selected hg hb h.2 p
  refine ⟨r,q,?_⟩
  intro K k D d X
  obtain ⟨c,t,u⟩ := (s K k D d).2
  refine ⟨c,t,((matched_draw hg hb h X p).and_eventually u).mono ?_⟩
  rintro n ⟨⟨hn,a,z,ha,m,f⟩,b,_,v⟩
  exact ⟨hn,a,z,ha,m,f,b,fun J j => v J j z m a ha⟩

theorem marked_obstruction (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (p : 0 < e) :
    ∃ q δ r : ℝ, q ∈ Set.Ioc (0:ℝ) 1 ∧ 0 < δ ∧ 0 < r ∧
      ∀ K : Kern, ‖K‖ ≤ r → ∀ D ∈ optimizerSet β (physicalF Γ β) K,
        let X := shiftedMark (β^2/4) K D
        physicalF Γ β X + 2*e ≤ ringFree Γ β X →
        ∃ᶠ n in atTop, 0 < n ∧ ∃ (a : ℕ → ℝ) (z : PowerDraw n),
          (∀ k, a k ∈ Set.Icc (1:ℝ) 2) ∧ z ∉ badPowers n ∧
          fixedGain Γ β X (commonTilt β γ a z) < physicalF Γ β X + e ∧
          δ < scalarFrequency Γ β X (commonTilt β γ a z) q δ := by
  obtain ⟨q,δ,r,i,j,b,g⟩ := scalar_witness hg hb p
  refine ⟨q,δ,r,i,j,b,?_⟩
  intro K k D d X w
  refine ((matched_draw hg hb h X p).and_eventually
    ((g K k D d).and (small_powers h.2 b))).mono ?_
  rintro n ⟨⟨hn,a,z,ha,m,f⟩,s,t⟩
  have v (x) := (uniform_cost hn m β γ a ha x).2.trans (t z m)
  refine ⟨hn,a,z,ha,m,f,s _ (common_meas β γ a z) v ?_⟩
  change e < ringFree Γ β X - fixedGain Γ β X (commonTilt β γ a z)
  linarith

-- REPORTS
end SK
end
end
#check SK.draw_tame
#print axioms SK.draw_tame
#check SK.drawn_bath
#print axioms SK.drawn_bath
#check SK.marked_obstruction
#print axioms SK.marked_obstruction
