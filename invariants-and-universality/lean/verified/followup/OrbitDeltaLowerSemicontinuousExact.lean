module
public import DarjiMatheronCommonHostsExact
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
open Set Function Filter Metric
open scoped Topology Classical BoundedContinuousFunction
universe u
namespace IU.CompactDynamics
noncomputable section

variable {K : Type u} [MetricSpace K] [CompactSpace K] [Nonempty K]

omit [Nonempty K] in
theorem eval_finite_iterate_continuous (n : ℕ) :
    Continuous fun p : C(K,K) × K => (p.1^[n]) p.2 := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact continuous_eval.comp (continuous_fst.prodMk ih)

omit [Nonempty K] in
theorem profile_distance_sublevel_closed (x : K) (r : ℝ) :
    IsClosed {p : (C(K,K) × C(K,K)) × K | dist (orbit p.1.1 x) (orbit p.1.2 p.2) ≤ r} := by
  have he :
      {p : (C(K,K) × C(K,K)) × K | dist (orbit p.1.1 x) (orbit p.1.2 p.2) ≤ r} =
      ⋂ n : ℕ, {p : (C(K,K) × C(K,K)) × K | dist ((p.1.1^[n]) x) ((p.1.2^[n]) p.2) ≤ r} := by
    ext p
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,BoundedContinuousFunction.dist_le_iff_of_nonempty,orbit_apply]
  rw [he]
  refine isClosed_iInter fun n => isClosed_le ?_ continuous_const
  exact ((eval_finite_iterate_continuous n).comp (continuous_fst.fst.prodMk continuous_const)).dist
    ((eval_finite_iterate_continuous n).comp (continuous_fst.snd.prodMk continuous_snd))

omit [Nonempty K] in
theorem profile_distance_point_sublevel_closed (S T : C(K,K)) (x : K) (r : ℝ) :
    IsClosed {y : K | dist (orbit S x) (orbit T y) ≤ r} := by
  let f : K → (C(K,K) × C(K,K)) × K := fun y => ((S,T),y)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  exact (profile_distance_sublevel_closed x r).preimage hf

theorem orbit_infDist_attained (S T : C(K,K)) (x : K) :
    ∃ y : K, dist (orbit S x) (orbit T y) = Metric.infDist (orbit S x) (orbitSet T) := by
  let d := Metric.infDist (orbit S x) (orbitSet T)
  let A (n : ℕ) := {y : K | dist (orbit S x) (orbit T y) ≤ d+orbitScale n}
  have hc (n : ℕ) : IsClosed (A n) := profile_distance_point_sublevel_closed S T x _
  have hm : Antitone A := by
    apply antitone_nat_of_succ_le
    intro n y hy
    change dist (orbit S x) (orbit T y) ≤ d+orbitScale (n+1) at hy
    change dist (orbit S x) (orbit T y) ≤ d+orbitScale n
    have hh : orbitScale (n+1) ≤ orbitScale n := by rw [orbitScale_succ]; linarith [orbitScale_pos n]
    exact hy.trans (add_le_add_right hh d)
  have hn (n : ℕ) : (A n).Nonempty := by
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := (Metric.infDist_lt_iff (orbitSet_nonempty T)).mp
      (lt_add_of_pos_right d (orbitScale_pos n))
    exact ⟨y,hy.le⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A (fun n => hm (Nat.le_succ n)) hn
    (hc 0).isCompact hc
  refine ⟨y,le_antisymm ?_ (Metric.infDist_le_dist_of_mem (Set.mem_range_self y))⟩
  have ht : Tendsto (fun n => d+orbitScale n) atTop (𝓝 d) := by
    simpa only [add_zero] using tendsto_orbitScale.const_add d
  exact ge_of_tendsto ht (Eventually.of_forall fun n => Set.mem_iInter.mp hy n)

theorem orbitDelta_le_iff_pointwise (S T : C(K,K)) {r : ℝ} :
    orbitDelta S T ≤ r ↔
      (∀ x, ∃ y, dist (orbit S x) (orbit T y) ≤ r) ∧
      (∀ y, ∃ x, dist (orbit T y) (orbit S x) ≤ r) := by
  constructor
  · intro h
    constructor
    · intro x
      obtain ⟨y,hy⟩ := orbit_infDist_attained S T x
      exact ⟨y,hy.trans_le ((Metric.infDist_le_hausdorffDist_of_mem
        (Set.mem_range_self x) (orbitEDist_finite S T)).trans h)⟩
    · intro y
      obtain ⟨x,hx⟩ := orbit_infDist_attained T S y
      exact ⟨x,hx.trans_le ((Metric.infDist_le_hausdorffDist_of_mem
        (Set.mem_range_self y) (orbitEDist_finite T S)).trans ((orbitDelta_comm T S).trans_le h))⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨y,hy⟩ := h₁ (Classical.arbitrary K)
    exact Metric.hausdorffDist_le_of_mem_dist (dist_nonneg.trans hy)
      (by rintro _ ⟨x,rfl⟩; obtain ⟨y,hy⟩ := h₁ x; exact ⟨orbit T y,Set.mem_range_self _,hy⟩)
      (by rintro _ ⟨y,rfl⟩; obtain ⟨x,hx⟩ := h₂ y; exact ⟨orbit S x,Set.mem_range_self _,hx⟩)

theorem orbitDelta_sublevel_closed (r : ℝ) :
    IsClosed {p : C(K,K) × C(K,K) | orbitDelta p.1 p.2 ≤ r} := by
  let A (x : K) : Set (C(K,K) × C(K,K)) :=
    Prod.fst '' {p : (C(K,K) × C(K,K)) × K | dist (orbit p.1.1 x) (orbit p.1.2 p.2) ≤ r}
  have hA (x : K) : IsClosed (A x) := isClosedMap_fst_of_compactSpace _ (profile_distance_sublevel_closed x r)
  have hm (p : C(K,K) × C(K,K)) (x : K) :
      p ∈ A x ↔ ∃ y, dist (orbit p.1 x) (orbit p.2 y) ≤ r := by
    constructor
    · rintro ⟨⟨p',y⟩,hy,rfl⟩
      exact ⟨y,hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨⟨p,y⟩,hy,rfl⟩
  have he : {p : C(K,K) × C(K,K) | orbitDelta p.1 p.2 ≤ r} =
    (⋂ x : K, A x) ∩ Prod.swap ⁻¹' (⋂ x : K, A x) := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_iInter,hm,Prod.fst_swap,Prod.snd_swap]
    exact orbitDelta_le_iff_pointwise p.1 p.2
  rw [he]
  exact (isClosed_iInter hA).inter ((isClosed_iInter hA).preimage continuous_swap)

theorem orbitDelta_superlevel_open (r : ℝ) :
    IsOpen {p : C(K,K) × C(K,K) | r < orbitDelta p.1 p.2} := by
  have he : {p : C(K,K) × C(K,K) | r < orbitDelta p.1 p.2} =
      {p : C(K,K) × C(K,K) | orbitDelta p.1 p.2 ≤ r}ᶜ := by
    ext p
    exact (not_le (a := orbitDelta p.1 p.2) (b := r)).symm
  rw [he]
  exact (orbitDelta_sublevel_closed (K := K) r).isOpen_compl

#print axioms orbitDelta_superlevel_open
end
end IU.CompactDynamics
