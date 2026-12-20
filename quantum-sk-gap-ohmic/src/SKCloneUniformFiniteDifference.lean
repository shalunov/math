module
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Filter Topology Set
namespace SK

variable {A : Type*}

/-- A finite normalized prediction lying between its entropy
finite difference and that difference less δ/2 has a unique uniform
limit when the exact tilted and untilted prices have uniform
limits, separately for each fixed positive δ. This works on the
whole input bias line and does not assume compact convergence. -/
theorem clone_uniform_prediction_of_finite_difference (g : ℕ→A→ℝ)
    (Q : ℝ→ℕ→A→ℝ) (Qlim : ℝ→A→ℝ)
    (hQ : ∀ d>0,TendstoUniformly (Q d) (Qlim d) atTop)
    (hSandwich : ∀ d>0,∀ n x,g n x≤Q d n x ∧ Q d n x≤g n x+d/2) :
    ∃ G : A→ℝ,TendstoUniformly g G atTop := by
  classical
  have hc (ε : ℝ) (hε : 0<ε) : ∃ N : ℕ,∀ k≥N,∀ l≥N,∀ x,dist (g k x) (g l x)<ε := by
    let d := ε/2
    have hd : 0<d := half_pos hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp (hQ d hd) (ε/4) (by positivity))
    refine ⟨N,fun k hk l hl x=>?_⟩
    have h₁ := hN k hk x
    have h₂ := hN l hl x
    have h₃ := hSandwich d hd k x
    have h₄ := hSandwich d hd l x
    rw [Real.dist_eq,abs_lt] at h₁ h₂ ⊢
    dsimp [d] at h₃ h₄
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,hε]
  have hC (x : A) : CauchySeq (fun n=>g n x) := Metric.cauchySeq_iff.mpr (fun ε hε=>by
    obtain ⟨N,hN⟩ := hc ε hε
    exact ⟨N,fun k hk l hl=>hN k hk l hl x⟩)
  choose G hG using fun x=>cauchySeq_tendsto_of_complete (hC x)
  refine ⟨G,Metric.tendstoUniformly_iff.mpr (fun ε hε=>?_ )⟩
  obtain ⟨N,hN⟩ := hc (ε/2) (half_pos hε)
  refine eventually_atTop.mpr ⟨N,fun n hn x=>?_⟩
  have hd : Tendsto (fun k=>dist (g k x) (g n x)) atTop (𝓝 (dist (G x) (g n x))) :=
    (hG x).dist tendsto_const_nhds
  have h : dist (G x) (g n x)≤ε/2 := le_of_tendsto hd
    (eventually_atTop.mpr ⟨N,fun k hk=>(hN k hk n hn x).le⟩)
  exact h.trans_lt (half_lt_self hε)

end SK
end
end
#print axioms SK.clone_uniform_prediction_of_finite_difference
