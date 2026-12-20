module
public import SKSplitTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

def nonstaticEvent (β ε : ℝ) (n : ℕ) := {z : Replicas n | ε^2 < nonstaticSq β z}

theorem nonstatic_event_meas (β ε : ℝ) (n : ℕ) : MeasurableSet (nonstaticEvent β ε n) :=
  measurableSet_lt measurable_const (nonstatic_tame β n).1

theorem two_replica_exp {ε : ℝ} (hg : 0 ≤ Γ) (hb : 0 < β) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ d : Cube n → ℝ,
      let μ := gibbsLoops d Γ β
      (μ.prod μ).real (nonstaticEvent β ε n) ≤ Real.exp (-(a*n)) := by
  obtain ⟨θ,ht,u⟩ := tilt_choice he Γ β
  obtain ⟨a,p,w⟩ := four_absorb u
  refine ⟨a,p,?_⟩
  filter_upwards [eventually_gt_atTop 0,w] with n hn z d
  let μ := gibbsLoops d Γ β
  have i : IsProbabilityMeasure μ := gibbs_probability d hg hb.le
  have b := (exp_markov (μ:=μ.prod μ) (nonstatic_tame β n)
    (show 0 < θ*n/2 by positivity) (ε^2)).trans (split_mgf hn d hg hb ht)
  rw [show (n:ℝ)*(β*Γ*(Real.cosh θ-1)) = β*Γ*n*(Real.cosh θ-1) by ring,
    show (n:ℝ)*(θ/2*ε^2) = θ*n/2*ε^2 by ring] at z
  exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp (b.trans z)

theorem sk_marked_exp : ∀ {Γ β ε : ℝ}, 0 < Γ → 0 < β → 0 < ε →
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ d : Cube n → ℝ,
    let μ := gibbsLoops d Γ β
    let X := fun z : History n × History n => crossQ β z.1 z.2
    let r := fun z => ∫ y, X z y ∂clock2
    (μ.prod μ).real {z | ε^2 < ∫ y, (X z y - r z)^2 ∂clock2} ≤ Real.exp (-(a*n)) := by
  intro Γ β ε hg hb he
  exact two_replica_exp hg.le hb he

-- REPORTS
end SK
end
end
#check SK.nonstatic_event_meas
#print axioms SK.nonstatic_event_meas
#check SK.two_replica_exp
#print axioms SK.two_replica_exp
#check SK.sk_marked_exp
#print axioms SK.sk_marked_exp
