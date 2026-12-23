module
public import OrbitCountableTreeExact

@[expose] public section
open Set Function Filter Metric
open scoped Topology Classical BoundedContinuousFunction
universe u
namespace IU.CompactDynamics
noncomputable section

def orbitScale (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem orbitScale_pos (n : ℕ) : 0 < orbitScale n := pow_pos (by norm_num) _

theorem orbitScale_succ (n : ℕ) : orbitScale (n+1) = orbitScale n / 2 := by
  rw [orbitScale,pow_succ,orbitScale]
  ring

theorem tendsto_orbitScale : Tendsto orbitScale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem profile_chain_bound {E : Type u} [MetricSpace E] {z : ℕ → E}
    (h : ∀ n, dist (z n) (z (n+1)) ≤ 4*orbitScale n) {n m : ℕ} (hnm : n ≤ m) :
    dist (z n) (z m) ≤ 8*(orbitScale n - orbitScale m) := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have := dist_triangle (z n) (z m) (z (m+1))
    have h' := h m
    rw [orbitScale_succ]
    linarith

theorem profile_chain_cauchy {E : Type u} [MetricSpace E] {z : ℕ → E}
    (h : ∀ n, dist (z n) (z (n+1)) ≤ 4*orbitScale n) : CauchySeq z := by
  refine cauchySeq_of_le_tendsto_0' (fun n => 8*orbitScale n) ?_ ?_
  · intro n m hnm
    have hb := profile_chain_bound h hnm
    have := (orbitScale_pos m).le
    linarith
  · simpa only [mul_zero] using tendsto_orbitScale.const_mul (8 : ℝ)

theorem profile_chain_tail {E : Type u} [MetricSpace E] {z : ℕ → E} {v : E}
    (h : ∀ n, dist (z n) (z (n+1)) ≤ 4*orbitScale n)
    (hv : Tendsto z atTop (𝓝 v)) (n : ℕ) : dist (z n) v ≤ 8*orbitScale n := by
  refine le_of_tendsto ((continuous_const.dist continuous_id).continuousAt.tendsto.comp hv) ?_
  filter_upwards [eventually_ge_atTop n] with m hnm
  change dist (z n) (z m) ≤ 8*orbitScale n
  have hb := profile_chain_bound h hnm
  have := (orbitScale_pos m).le
  linarith

variable {K : Type u} [MetricSpace K] [CompactSpace K] [Nonempty K]

def profileOrbitEdge (T : ProfileNode → C(K,K)) (q : ProfileNode) (n : ℕ) (x y : K) : Prop :=
  dist (orbit (T q) x) (orbit (T (n::q)) y) ≤
    orbitDelta (T q) (T (n::q)) + orbitScale q.length

theorem profileOrbitEdge_left (T : ProfileNode → C(K,K)) (q : ProfileNode) (n : ℕ) (x : K) :
    ∃ y, profileOrbitEdge T q n x y := by
  obtain ⟨y,hy⟩ := orbitDelta_exists_close (S := T q) (T := T (n::q))
    (lt_add_of_pos_right _ (orbitScale_pos q.length)) x
  exact ⟨y,hy.le⟩

theorem profileOrbitEdge_right (T : ProfileNode → C(K,K)) (q : ProfileNode) (n : ℕ) (y : K) :
    ∃ x, profileOrbitEdge T q n x y := by
  obtain ⟨x,hx⟩ := orbitDelta_exists_close (S := T (n::q)) (T := T q)
    (lt_add_of_pos_right _ (orbitScale_pos q.length)) y
  exact ⟨x,by rw [profileOrbitEdge,dist_comm,orbitDelta_comm]; exact hx.le⟩

def profileTreeSet (T : ProfileNode → C(K,K)) : Set (ProfileNode → K) :=
  {p | ∀ q n, profileOrbitEdge T q n (p q) (p (n::q))}

abbrev ProfileTree (T : ProfileNode → C(K,K)) := ↥(profileTreeSet T)

omit [Nonempty K] in
theorem profileTreeSet_isClosed (T : ProfileNode → C(K,K)) : IsClosed (profileTreeSet T) := by
  have he : profileTreeSet T = ⋂ (q : ProfileNode) (n : ℕ) (k : ℕ),
      {p | dist ((T q)^[k] (p q)) ((T (n::q))^[k] (p (n::q))) ≤
        orbitDelta (T q) (T (n::q)) + orbitScale q.length} := by
    ext p
    simp only [profileTreeSet,Set.mem_ofPred_eq,Set.mem_iInter,profileOrbitEdge,
      BoundedContinuousFunction.dist_le_iff_of_nonempty,orbit_apply]
  rw [he]
  exact isClosed_iInter fun q => isClosed_iInter fun n => isClosed_iInter fun k =>
    isClosed_le (((T q).continuous.iterate k).comp (continuous_apply q) |>.dist
      (((T (n::q)).continuous.iterate k).comp (continuous_apply (n::q)))) continuous_const

instance profileTree_compact (T : ProfileNode → C(K,K)) : CompactSpace (ProfileTree T) :=
  isCompact_iff_compactSpace.mp (profileTreeSet_isClosed T).isCompact

instance profileTree_metrizable (T : ProfileNode → C(K,K)) :
    TopologicalSpace.MetrizableSpace (ProfileTree T) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace ↥(profileTreeSet T))

theorem profileTree_projection_onto (T : ProfileNode → C(K,K)) (q : ProfileNode) (x : K) :
    ∃ p : ProfileTree T, p.val q = x := by
  obtain ⟨p,hp,hx⟩ := rooted_tree_projections_onto (profileOrbitEdge T)
    (profileOrbitEdge_left T) (profileOrbitEdge_right T) q x
  exact ⟨⟨p,hp⟩,hx⟩

instance profileTree_nonempty (T : ProfileNode → C(K,K)) : Nonempty (ProfileTree T) :=
  ⟨(profileTree_projection_onto T [] (Classical.arbitrary K)).choose⟩

def profileTreeShift (T : ProfileNode → C(K,K)) : C(ProfileTree T, ProfileTree T) := by
  let f (p : ProfileTree T) (q : ProfileNode) := T q (p.val q)
  have hf (p : ProfileTree T) : f p ∈ profileTreeSet T := by
    intro q n
    refine BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr fun k => ?_
    change dist (orbit (T q) (T q (p.val q)) k) (orbit (T (n::q)) (T (n::q) (p.val (n::q))) k) ≤ _
    rw [orbit_shift,orbit_shift]
    exact (BoundedContinuousFunction.dist_coe_le_dist (k+1)).trans (p.property q n)
  refine ⟨fun p => ⟨f p,hf p⟩,?_⟩
  exact (continuous_pi fun q => (T q).continuous.comp ((continuous_apply q).comp continuous_subtype_val)).subtype_mk hf

omit [Nonempty K] in
theorem profileTreeShift_apply (T : ProfileNode → C(K,K)) (p : ProfileTree T) (q : ProfileNode) :
    (profileTreeShift T p).val q = T q (p.val q) := rfl

def profileBranch (a : ℕ → ℕ) : ℕ → ProfileNode
  | 0 => [a 0]
  | n+1 => a (n+1) :: profileBranch a n

theorem profileBranch_length (a : ℕ → ℕ) (n : ℕ) : (profileBranch a n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [profileBranch,List.length_cons,ih]

def nodeSample (g : ℕ → C(K,K)) : ProfileNode → C(K,K)
  | [] => g 0
  | n::_ => g n

omit [CompactSpace K] [Nonempty K] in
theorem nodeSample_branch (g : ℕ → C(K,K)) (a : ℕ → ℕ) (n : ℕ) :
    nodeSample g (profileBranch a n) = g (a n) := by
  cases n <;> rfl

def branchValue (g : ℕ → C(K,K)) (a : ℕ → ℕ)
    (p : ProfileTree (nodeSample g)) (n : ℕ) : ℕ →ᵇ K :=
  orbit (nodeSample g (profileBranch a n)) (p.val (profileBranch a n))

theorem branchValue_step (g : ℕ → C(K,K)) (a : ℕ → ℕ) (T : C(K,K))
    (ha : ∀ n, orbitDelta (g (a n)) T < orbitScale n)
    (p : ProfileTree (nodeSample g)) (n : ℕ) :
    dist (branchValue g a p n) (branchValue g a p (n+1)) ≤ 4*orbitScale n := by
  have h := p.property (profileBranch a n) (a (n+1))
  change dist (branchValue g a p n) (branchValue g a p (n+1)) ≤
    orbitDelta (nodeSample g (profileBranch a n)) (nodeSample g (profileBranch a (n+1))) +
      orbitScale (profileBranch a n).length at h
  rw [nodeSample_branch,nodeSample_branch,profileBranch_length] at h
  have ht := orbitDelta_triangle (g (a n)) T (g (a (n+1)))
  rw [orbitDelta_comm T (g (a (n+1)))] at ht
  have h₁ := ha n
  have h₂ := ha (n+1)
  rw [orbitScale_succ] at h h₂
  have h₃ := orbitScale_pos n
  linarith

end
end IU.CompactDynamics
