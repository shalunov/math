module
public import OrbitTreeHostExact
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section
open Set Function Filter Metric
open scoped Topology Classical BoundedContinuousFunction
universe u v
namespace IU.CompactDynamics
noncomputable section

theorem tendsto_profile_close {E : Type u} [MetricSpace E] {z w : ℕ → E} {limit : E}
    (hz : Tendsto z atTop (𝓝 limit)) {C : ℝ}
    (hc : ∀ n, dist (w n) (z n) ≤ C*orbitScale n) :
    Tendsto w atTop (𝓝 limit) := by
  have ht : Tendsto (fun n => C*orbitScale n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_orbitScale.const_mul C
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hz (ε/2) (half_pos he)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨max N M,fun n hn => ?_⟩
  have h₁ := hN n ((le_max_left _ _).trans hn)
  have h₂ : C*orbitScale n < ε/2 := hM n ((le_max_right _ _).trans hn)
  have h₃ := dist_triangle (w n) (z n) limit
  have h₄ := hc n
  linarith

variable {K : Type u} [MetricSpace K] [CompactSpace K] [Nonempty K]

theorem branchLimit_exists {g : ℕ → C(K,K)} {a : ℕ → ℕ} {T : C(K,K)}
    (ha : ∀ n, orbitDelta (g (a n)) T < orbitScale n) (p : ProfileTree (nodeSample g)) :
    ∃ v : ℕ →ᵇ K, Tendsto (branchValue g a p) atTop (𝓝 v) :=
  cauchySeq_tendsto_of_complete (profile_chain_cauchy (branchValue_step g a T ha p))

def branchLimit {g : ℕ → C(K,K)} {a : ℕ → ℕ} {T : C(K,K)}
    (ha : ∀ n, orbitDelta (g (a n)) T < orbitScale n) (p : ProfileTree (nodeSample g)) : ℕ →ᵇ K :=
  (branchLimit_exists ha p).choose

theorem branchLimit_tendsto {g : ℕ → C(K,K)} {a : ℕ → ℕ} {T : C(K,K)}
    (ha : ∀ n, orbitDelta (g (a n)) T < orbitScale n) (p : ProfileTree (nodeSample g)) :
    Tendsto (branchValue g a p) atTop (𝓝 (branchLimit ha p)) :=
  (branchLimit_exists ha p).choose_spec

theorem branchLimit_tail {g : ℕ → C(K,K)} {a : ℕ → ℕ} {T : C(K,K)}
    (ha : ∀ n, orbitDelta (g (a n)) T < orbitScale n) (p : ProfileTree (nodeSample g)) (n : ℕ) :
    dist (branchValue g a p n) (branchLimit ha p) ≤ 8*orbitScale n :=
  profile_chain_tail (branchValue_step g a T ha p) (branchLimit_tendsto ha p) n

theorem branchLimit_mem {g : ℕ → C(K,K)} {a : ℕ → ℕ} {T : C(K,K)}
    (ha : ∀ n, orbitDelta (g (a n)) T < orbitScale n) (p : ProfileTree (nodeSample g)) :
    branchLimit ha p ∈ orbitSet T := by
  have hp (n : ℕ) : ∃ y : K, dist (branchValue g a p n) (orbit T y) < orbitScale n := by
    refine orbitDelta_exists_close (S := nodeSample g (profileBranch a n)) (T := T)
      ?_ (p.val (profileBranch a n))
    rw [nodeSample_branch]
    exact ha n
  choose y hy using hp
  have hl : Tendsto (fun n => orbit T (y n)) atTop (𝓝 (branchLimit ha p)) := by
    apply tendsto_profile_close (branchLimit_tendsto ha p) (C := 1)
    intro n
    rw [dist_comm,one_mul]
    exact (hy n).le
  exact (orbitSet_isClosed T).mem_of_tendsto hl (Eventually.of_forall fun _ => Set.mem_range_self _)

def branchFactor {g : ℕ → C(K,K)} {a : ℕ → ℕ} {T : C(K,K)}
    (ha : ∀ n, orbitDelta (g (a n)) T < orbitScale n) : C(ProfileTree (nodeSample g),K) := by
  let f (p : ProfileTree (nodeSample g)) := branchLimit ha p 0
  refine ⟨f,?_⟩
  have hb : Tendsto (fun n => 8*orbitScale n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_orbitScale.const_mul (8 : ℝ)
  have h : TendstoUniformly (fun n p => branchValue g a p n 0) f atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn p
    change dist (branchLimit ha p 0) (branchValue g a p n 0) < ε
    rw [dist_comm]
    exact ((BoundedContinuousFunction.dist_coe_le_dist 0).trans (branchLimit_tail ha p n)).trans_lt hn
  apply h.continuous
  apply Eventually.frequently
  apply Eventually.of_forall
  intro n
  change Continuous fun p : ProfileTree (nodeSample g) => p.val (profileBranch a n)
  exact (continuous_apply _).comp continuous_subtype_val

@[simp] theorem branchFactor_apply {g : ℕ → C(K,K)} {a : ℕ → ℕ} {T : C(K,K)}
    (ha : ∀ n, orbitDelta (g (a n)) T < orbitScale n) (p : ProfileTree (nodeSample g)) :
    branchFactor ha p = branchLimit ha p 0 := rfl

theorem branchFactor_equivariant {g : ℕ → C(K,K)} {a : ℕ → ℕ} {T : C(K,K)}
    (ha : ∀ n, orbitDelta (g (a n)) T < orbitScale n) (p : ProfileTree (nodeSample g)) :
    branchFactor ha (profileTreeShift (nodeSample g) p) = T (branchFactor ha p) := by
  let U := profileTreeShift (nodeSample g)
  have h₀ : Tendsto (fun n => branchValue g a (U p) n 0) atTop (𝓝 (branchFactor ha (U p))) :=
    (BoundedContinuousFunction.lipschitz_eval_const 0).continuous.continuousAt.tendsto.comp
      (branchLimit_tendsto ha (U p))
  have h₁ : Tendsto (fun n => branchValue g a p n 1) atTop (𝓝 (branchLimit ha p 1)) :=
    (BoundedContinuousFunction.lipschitz_eval_const 1).continuous.continuousAt.tendsto.comp
      (branchLimit_tendsto ha p)
  have hsame (n : ℕ) : branchValue g a (U p) n 0 = branchValue g a p n 1 := by
    simp only [branchValue,U,profileTreeShift_apply,orbit_apply,Function.iterate_zero,Function.iterate_one,id_eq]
  simp_rw [hsame] at h₀
  have h₀₁ := tendsto_nhds_unique h₀ h₁
  obtain ⟨x,hx⟩ := branchLimit_mem ha p
  rw [show profileTreeShift (nodeSample g) p = U p from rfl,h₀₁,branchFactor_apply,← hx,orbit_zero]
  exact orbit_succ T x 0

theorem branchFactor_surjective {g : ℕ → C(K,K)} {a : ℕ → ℕ} {T : C(K,K)}
    (ha : ∀ n, orbitDelta (g (a n)) T < orbitScale n) : Function.Surjective (branchFactor ha) := by
  intro x
  have H (n : ℕ) : ∃ y : K,
      dist (orbit T x) (orbit (nodeSample g (profileBranch a n)) y) < orbitScale n := by
    apply orbitDelta_exists_close
    rw [orbitDelta_comm,nodeSample_branch]
    exact ha n
  choose y hy using H
  choose p hp using fun n => profileTree_projection_onto (nodeSample g) (profileBranch a n) (y n)
  have hDist (n : ℕ) : dist (branchFactor ha (p n)) x ≤ 9*orbitScale n := by
    have hf : dist (branchFactor ha (p n)) (y n) ≤ 8*orbitScale n := by
      rw [show y n = (p n).val (profileBranch a n) from (hp n).symm,branchFactor_apply,dist_comm]
      have hh : dist (branchValue g a (p n) n 0) (branchLimit ha (p n) 0) ≤ 8*orbitScale n :=
        (BoundedContinuousFunction.dist_coe_le_dist 0).trans (branchLimit_tail ha (p n) n)
      exact hh
    have hx : dist x (y n) < orbitScale n :=
      (BoundedContinuousFunction.dist_coe_le_dist 0).trans_lt (hy n)
    have hh := dist_triangle (branchFactor ha (p n)) (y n) x
    rw [dist_comm (y n) x] at hh
    linarith
  have ht : Tendsto (fun n => branchFactor ha (p n)) atTop (𝓝 x) :=
    tendsto_profile_close tendsto_const_nhds hDist
  exact (isCompact_range (branchFactor ha).continuous).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun _ => Set.mem_range_self _)

def Factors {X : Type v} {Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    (U : C(X,X)) (T : C(Z,Z)) : Prop :=
  ∃ f : C(X,Z), Function.Surjective f ∧ ∀ x, f (U x) = T (f x)

end
end IU.CompactDynamics
