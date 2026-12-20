module
public import SKOneBathSample

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}

theorem fixed_condition (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (X : Kern)
    {V : History n → ℝ} (v : Tame V) :
    Integrable (fun J => bathW Γ β X (markedBath Γ β X V J)) (disorder n) ∧
    fixedGain Γ β X V - ringFree Γ β X =
      ∫ J, bathW Γ β X (markedBath Γ β X V J) ∂disorder n := by
  obtain ⟨i,j⟩ := conditional_loss hg hb hn X v
  obtain ⟨k,l⟩ := condition_rows hg hb hn X v (tame_const 0) (restore_tame β)
  have h : Integrable (fun J => wickValue ((markedBath Γ β X V J).prod (ringLaw Γ β X))
      (fun _ => 0) (rowLoad β)) (disorder n) := by
    refine i.neg.congr (Eventually.of_forall fun J => ?_)
    simp only [Pi.neg_apply,liveLoss,rowLoss,neg_neg]
  refine ⟨h.sub k,?_⟩
  rw [fixedGain,j,l]
  unfold bathW
  rw [integral_sub h k]
  unfold liveLoss rowLoss
  rw [integral_neg]
  ring

def idealTest (Γ : ℝ) (hb : 0 < β) (γ : ℝ) (D X : Kern) (W : CovPanel m → ℝ)
    (a : ℕ → ℝ) (z : Combined n) :=
  sampleTest Γ β γ X a (idealBath Γ hb D X W) z

theorem ideal_cap [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β) (D X : Kern)
    (w : WickExtension m W) (z : Combined n) [IsProbabilityMeasure (livePaths Γ β γ X a z)] :
    |idealTest Γ hb γ D X W a z| ≤ 2*covBound β D := by
  have := ring_prob hg hb X
  exact abs_prob (fun _ => scalar_sample_bound hb D w _)

theorem fixed_gap_cap [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (D X : Kern)
    (w : WickExtension m W) {z : PowerDraw n} (v : Tame (commonTilt β γ a z)) :
    |fixedGain Γ β X (commonTilt β γ a z) - ringFree Γ β X -
      (∫ J, idealTest Γ hb γ D X W a (J,z) ∂disorder n)| ≤ 2*gridBill β D := by
  rw [(fixed_condition hg hb hn X v).2]
  have g (J) : IsProbabilityMeasure (markedBath Γ β X (commonTilt β γ a z) J) :=
    marked_bath_prob hg hb X v J
  have f (J : Sample n) : |idealTest Γ hb γ D X W a (J,z)| ≤ 2*covBound β D := by
    have : IsProbabilityMeasure (livePaths Γ β γ X a (J,z)) := g J
    exact ideal_cap hg hb D X w _
  exact (abs_sub ..).trans ((add_le_add (abs_prob (fun J => bathW_bound hg hb hn X
    (markedBath Γ β X (commonTilt β γ a z) J))) (abs_prob f)).trans_eq (by unfold gridBill;ring))

theorem ae_cost_outside {P : Type} [MeasurableSpace P] {ξ : Measure P} [IsProbabilityMeasure ξ]
    {f g : P → ℝ} (u : Integrable f ξ) (v : Integrable g ξ)
    {b C c : ℝ} (h : 0 ≤ b) (hc : 0 ≤ C) (S : Set P) (l : ξ.real S ≤ c)
    (w : ∀ᵐ p ∂ξ, |f p - g p| ≤ C) (r : ∀ᵐ p ∂ξ, p ∉ S → |f p - g p| ≤ b) :
    |(∫ p, f p ∂ξ) - ∫ p, g p ∂ξ| ≤ b + c*C := by
  let A := {p | ¬ (p ∉ S → |f p - g p| ≤ b)}
  have t : ξ A = 0 := ae_iff.mp r
  have e : ξ.real (S ∪ A) ≤ c := (measureReal_union_le S A).trans (by simpa [measureReal_def,t] using l)
  exact cost_outside u v h hc _ e w (fun p q =>
    (not_not.mp fun a => q (Or.inr a)) (fun a => q (Or.inl a)))

-- REPORTS
end SK
end
end
#check SK.fixed_condition
#print axioms SK.fixed_condition
#check SK.ideal_cap
#print axioms SK.ideal_cap
#check SK.fixed_gap_cap
#print axioms SK.fixed_gap_cap
#check SK.ae_cost_outside
#print axioms SK.ae_cost_outside
