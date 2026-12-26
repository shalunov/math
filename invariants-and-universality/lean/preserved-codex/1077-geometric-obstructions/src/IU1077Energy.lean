import IU1077TriangleSpace
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Subgroup Finset

variable [MetricSpace Space]

def energy (K : Subgroup E) [Fintype K] (o p : Space) : ℝ :=
  ∑ g : K, dist p (g.val • o)^2

theorem lower (K : Subgroup E) [Fintype K] (o p : Space) :
    dist p o ^ 2 ≤ energy K o p := by
  have h := Finset.single_le_sum (f := fun g : K => dist p (g.val • o)^2)
    (fun g _ => sq_nonneg _) (Finset.mem_univ (1 : K))
  simpa [energy] using h

theorem minimizer [ProperSpace Space] (K : Subgroup E) [Fintype K] (o : Space) :
    ∃ p, ∀ q, energy K o p ≤ energy K o q := by
  let r := Real.sqrt (energy K o o)
  have ho : o ∈ Metric.closedBall o r :=
    Metric.mem_closedBall_self (Real.sqrt_nonneg _)
  have hc : Continuous (energy K o) := continuous_finsetSum _
    (fun _ _ => (continuous_id.dist continuous_const).pow 2)
  obtain ⟨p,_,hp⟩ := (isCompact_closedBall o r).exists_isMinOn ⟨o,ho⟩ hc.continuousOn
  refine ⟨p,fun q => ?_⟩
  by_cases h : energy K o q ≤ energy K o o
  · exact hp (Metric.mem_closedBall.mpr (Real.le_sqrt_of_sq_le ((lower K o q).trans h)))
  exact (show energy K o p ≤ energy K o o from hp ho).trans (le_of_not_ge h)

def distanceInvariant : Prop :=
  ∀ (g : E) (x y : Space), dist (g • x) (g • y) = dist x y

def midpointInequality : Prop :=
  ∀ x y : Space, ∃ m : Space, ∀ z : Space,
    dist m z ^ 2 ≤ (dist x z ^ 2 + dist y z ^ 2)/2 - dist x y ^ 2/4

theorem energy_invariant (h : distanceInvariant) (K : Subgroup E) [Fintype K]
    (o p : Space) (u : K) : energy K o (u.val • p) = energy K o p := by
  unfold energy
  rw [← Equiv.sum_comp (Equiv.mulLeft u) (fun g : K => dist (u.val • p) (g.val • o)^2)]
  apply Finset.sum_congr rfl
  intro g _
  change dist (u.val • p) ((u.val*g.val) • o)^2 = _
  rw [mul_smul,h]

theorem energy_unique (h : midpointInequality) (K : Subgroup E) [Fintype K]
    (o p q : Space) (hp : ∀ x, energy K o p ≤ energy K o x)
    (he : energy K o q = energy K o p) : p = q := by
  by_contra hn
  obtain ⟨m,hm⟩ := h p q
  have hl : energy K o m < (energy K o p + energy K o q)/2 := by
    unfold energy
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro g _
    exact (hm _).trans_lt (sub_lt_self _ (div_pos (sq_pos_of_pos
      (dist_pos.mpr hn)) (by norm_num)))
  rw [he,add_self_div_two] at hl
  exact (hp m).not_gt hl

theorem fixed [ProperSpace Space] (h : distanceInvariant) (hm : midpointInequality)
    (K : Subgroup E) [Finite K] : ∃ p : Space, ∀ g ∈ K, g • p = p := by
  let := Fintype.ofFinite K
  let o := atPoint .va 1
  obtain ⟨p,hp⟩ := minimizer K o
  exact ⟨p,fun g hg => (energy_unique hm K o p (g • p) hp
    (energy_invariant h K o p ⟨g,hg⟩)).symm⟩

theorem finite_into_vertex [ProperSpace Space] (h : distanceInvariant) (hm : midpointInequality)
    (K : Subgroup E) [Finite K] :
    ∃ u H, Local H ∧ ∀ g ∈ K, u⁻¹*g*u ∈ H := by
  obtain ⟨p,hp⟩ := fixed h hm K
  obtain ⟨u,H,hl,hf⟩ := stabilizer_local p
  exact ⟨u,H,hl,fun g hg => hf g (hp g hg)⟩

theorem remove_torsion [ProperSpace Space] (h : distanceInvariant) (hm : midpointInequality)
    (g : E) (hg : g ∈ Seed) (hf : IsOfFinOrder g) : g = 1 := by
  have : Finite (zpowers g) := hf.finite_zpowers
  obtain ⟨p,hp⟩ := fixed h hm (zpowers g)
  exact free_on_space g hg p (hp _ (mem_zpowers _))

end
end IU1077.Cap.Development
