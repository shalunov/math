module
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.PiNat

@[expose] public section
open Set Function Filter Metric Bornology
open scoped BoundedContinuousFunction Topology
universe u v
namespace IU.CompactDynamics
noncomputable section

variable {K : Type u} [MetricSpace K] [CompactSpace K] [Nonempty K]

omit [Nonempty K] in
def boundedSequence (p : ℕ → K) : ℕ →ᵇ K :=
  .mkOfBound ⟨p,continuous_of_discreteTopology⟩ (Metric.diam (Set.univ : Set K))
    (fun _ _ => Metric.dist_le_diam_of_mem (isCompact_univ : IsCompact (Set.univ : Set K)).isBounded trivial trivial)

omit [Nonempty K] in
@[simp] theorem boundedSequence_apply (p : ℕ → K) (n : ℕ) : boundedSequence p n = p n := rfl

omit [Nonempty K] in
def orbit (T : C(K,K)) (x : K) : ℕ →ᵇ K := boundedSequence ((fun n => T^[n] x))

omit [Nonempty K] in
@[simp] theorem orbit_apply (T : C(K,K)) (x : K) (n : ℕ) : orbit T x n = (T^[n]) x := rfl

omit [Nonempty K] in
@[simp] theorem orbit_zero (T : C(K,K)) (x : K) : orbit T x 0 = x := rfl

omit [Nonempty K] in
theorem orbit_succ (T : C(K,K)) (x : K) (n : ℕ) :
    orbit T x (n+1) = T (orbit T x n) := Function.iterate_succ_apply' _ _ _

omit [Nonempty K] in
theorem orbit_shift (T : C(K,K)) (x : K) (n : ℕ) :
    orbit T (T x) n = orbit T x (n+1) := (Function.iterate_succ_apply _ _ _).symm

omit [Nonempty K] in
def orbitSet (T : C(K,K)) : Set (ℕ →ᵇ K) := Set.range (orbit T)

theorem orbitSet_nonempty (T : C(K,K)) : (orbitSet T).Nonempty := Set.range_nonempty _

omit [Nonempty K] in
theorem boundedSequences_bounded : Bornology.IsBounded (Set.univ : Set (ℕ →ᵇ K)) := by
  refine Metric.isBounded_iff.mpr ⟨Metric.diam (Set.univ : Set K),?_⟩
  intro x _ y _
  exact (BoundedContinuousFunction.dist_le_iff_of_nonempty).2
    (fun _ => Metric.dist_le_diam_of_mem (isCompact_univ : IsCompact (Set.univ : Set K)).isBounded trivial trivial)

omit [Nonempty K] in
theorem orbitSet_isClosed (T : C(K,K)) : IsClosed (orbitSet T) := by
  have heq : orbitSet T = ⋂ n : ℕ, {p | p (n+1) = T (p n)} := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact Set.mem_iInter.mpr (orbit_succ T x)
    · intro h
      refine ⟨p 0,BoundedContinuousFunction.ext ?_⟩
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact (orbit_succ T _ _).trans ((congrArg T ih).trans ((Set.mem_iInter.mp h n : p (n+1) = T (p n)).symm))
  rw [heq]
  exact isClosed_iInter fun n => isClosed_eq
    ((BoundedContinuousFunction.lipschitz_eval_const (n+1)).continuous)
    (T.continuous.comp ((BoundedContinuousFunction.lipschitz_eval_const n).continuous))

omit [Nonempty K] in
def orbitDelta (S T : C(K,K)) : ℝ := Metric.hausdorffDist (orbitSet S) (orbitSet T)

theorem orbitEDist_finite (S T : C(K,K)) :
    Metric.hausdorffEDist (orbitSet S) (orbitSet T) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (orbitSet_nonempty S) (orbitSet_nonempty T)
    (boundedSequences_bounded.subset (Set.subset_univ _))
    (boundedSequences_bounded.subset (Set.subset_univ _))

omit [Nonempty K] in
theorem orbitDelta_nonneg (S T : C(K,K)) : 0 ≤ orbitDelta S T :=
  Metric.hausdorffDist_nonneg

omit [Nonempty K] in
theorem orbitDelta_comm (S T : C(K,K)) : orbitDelta S T = orbitDelta T S :=
  Metric.hausdorffDist_comm

theorem orbitDelta_triangle (S T U : C(K,K)) : orbitDelta S U ≤ orbitDelta S T + orbitDelta T U :=
  Metric.hausdorffDist_triangle (orbitEDist_finite S T)

theorem orbitDelta_eq_zero_iff (S T : C(K,K)) : orbitDelta S T = 0 ↔ S = T := by
  refine ⟨fun h => ?_,fun h => h ▸ Metric.hausdorffDist_self_zero⟩
  have he := (orbitSet_isClosed S).hausdorffDist_zero_iff_eq (orbitSet_isClosed T)
    (orbitEDist_finite S T) |>.mp h
  apply ContinuousMap.ext
  intro x
  have hx : orbit S x ∈ orbitSet T := he ▸ Set.mem_range_self x
  obtain ⟨y,hy⟩ := hx
  have hy₀ : y = x := congrArg (fun p : ℕ →ᵇ K => p 0) hy
  have hy₁ : T y = S x := congrArg (fun p : ℕ →ᵇ K => p 1) hy
  exact hy₁.symm.trans (congrArg T hy₀)

theorem orbitDelta_exists_close {S T : C(K,K)} {r : ℝ} (h : orbitDelta S T < r) (x : K) :
    ∃ y : K, dist (orbit S x) (orbit T y) < r := by
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
    (show orbit S x ∈ orbitSet S from Set.mem_range_self x) h (orbitEDist_finite S T)
  exact ⟨y,hy⟩


omit [Nonempty K] in
theorem orbitDistance_point_formula (S T : C(K,K)) (x y : K) :
    dist (orbit S x) (orbit T y) = ⨆ n : ℕ, dist ((S^[n]) x) ((T^[n]) y) :=
  BoundedContinuousFunction.dist_eq_iSup

theorem orbitDistance_inf_formula (S T : C(K,K)) (x : K) :
    Metric.infDist (orbit S x) (orbitSet T) =
      ⨅ y : K, ⨆ n : ℕ, dist ((S^[n]) x) ((T^[n]) y) := by
  let _ : Nonempty (orbitSet T) := (orbitSet_nonempty T).to_subtype
  rw [Metric.infDist_eq_iInf]
  apply le_antisymm
  · apply le_ciInf
    intro y
    rw [← orbitDistance_point_formula]
    refine ciInf_le (f := fun z : orbitSet T => dist (orbit S x) z.val) ?_ ⟨orbit T y,Set.mem_range_self y⟩
    refine ⟨0,?_⟩
    rintro _ ⟨_,rfl⟩
    exact dist_nonneg
  · apply le_ciInf
    rintro ⟨p,⟨y,rfl⟩⟩
    rw [orbitDistance_point_formula]
    apply ciInf_le
    refine ⟨0,?_⟩
    rintro _ ⟨y,rfl⟩
    change 0 ≤ ⨆ n : ℕ, dist ((S^[n]) x) ((T^[n]) y)
    rw [← orbitDistance_point_formula]
    exact dist_nonneg

theorem orbitDelta_sup_inf_formula (S T : C(K,K)) :
    orbitDelta S T = max (⨆ x : K, ⨅ y : K, ⨆ n : ℕ, dist ((S^[n]) x) ((T^[n]) y))
      (⨆ y : K, ⨅ x : K, ⨆ n : ℕ, dist ((S^[n]) x) ((T^[n]) y)) := by
  simp_rw [← orbitDistance_point_formula]
  have hA : (fun x : K => ⨅ y : K, dist (orbit S x) (orbit T y)) =
      fun x : K => Metric.infDist (orbit S x) (orbitSet T) := by
    funext x
    rw [orbitDistance_inf_formula]
    simp_rw [orbitDistance_point_formula]
  have hB : (fun y : K => ⨅ x : K, dist (orbit S x) (orbit T y)) =
      fun y : K => Metric.infDist (orbit T y) (orbitSet S) := by
    funext y
    simp_rw [dist_comm (orbit S _) (orbit T y)]
    rw [orbitDistance_inf_formula]
    simp_rw [orbitDistance_point_formula]
  rw [show (⨆ x : K, ⨅ y : K, dist (orbit S x) (orbit T y)) =
    (⨆ x : K, Metric.infDist (orbit S x) (orbitSet T)) from congrArg iSup hA]
  rw [show (⨆ y : K, ⨅ x : K, dist (orbit S x) (orbit T y)) =
    (⨆ y : K, Metric.infDist (orbit T y) (orbitSet S)) from congrArg iSup hB]
  have h₁ (x : K) : Metric.infDist (orbit S x) (orbitSet T) ≤ orbitDelta S T :=
    Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self x) (orbitEDist_finite S T)
  have h₂ (y : K) : Metric.infDist (orbit T y) (orbitSet S) ≤ orbitDelta S T :=
    (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self y) (orbitEDist_finite T S)).trans_eq
      (orbitDelta_comm T S)
  refine le_antisymm ?_ (max_le (ciSup_le h₁) (ciSup_le h₂))
  have b₁ : BddAbove (Set.range (fun x : K => Metric.infDist (orbit S x) (orbitSet T))) :=
    ⟨orbitDelta S T,Set.forall_mem_range.mpr h₁⟩
  have b₂ : BddAbove (Set.range (fun y : K => Metric.infDist (orbit T y) (orbitSet S))) :=
    ⟨orbitDelta S T,Set.forall_mem_range.mpr h₂⟩
  exact Metric.hausdorffDist_le_of_infDist
    ((Metric.infDist_nonneg.trans (le_ciSup b₁ (Classical.arbitrary K))).trans (le_max_left _ _))
    (by rintro _ ⟨x,rfl⟩; exact (le_ciSup b₁ x).trans (le_max_left _ _))
    (by rintro _ ⟨y,rfl⟩; exact (le_ciSup b₂ y).trans (le_max_right _ _))

/-- Separability for the actual profile metric and in the target family itself. -/
def OrbitSeparable (F : Set C(K,K)) : Prop :=
  ∃ D : Set C(K,K), D.Countable ∧ D ⊆ F ∧
    ∀ T ∈ F, ∀ ε : ℝ, 0 < ε → ∃ S ∈ D, orbitDelta S T < ε



structure OrbitMetricPoint (K : Type u) [TopologicalSpace K] where
  map : C(K,K)

instance orbitMetricSpace : MetricSpace (OrbitMetricPoint K) where
  dist x y := orbitDelta x.map y.map
  dist_self _ := Metric.hausdorffDist_self_zero
  dist_comm x y := orbitDelta_comm x.map y.map
  dist_triangle x y z := orbitDelta_triangle x.map y.map z.map
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    cases (orbitDelta_eq_zero_iff x y).mp h
    rfl

abbrev OrbitMetricFamily (F : Set C(K,K)) := {T : OrbitMetricPoint K // T.map ∈ F}

theorem orbitMetricFamily_dist (F : Set C(K,K)) (S T : OrbitMetricFamily F) :
    dist S T = orbitDelta S.val.map T.val.map := rfl

theorem orbitSeparable_iff_metric_separable (F : Set C(K,K)) :
    OrbitSeparable F ↔ TopologicalSpace.SeparableSpace (OrbitMetricFamily F) := by
  let f (T : OrbitMetricFamily F) := T.val.map
  have hi : Function.Injective f := by
    rintro ⟨⟨S⟩,_⟩ ⟨⟨T⟩,_⟩ he
    change S = T at he
    cases he
    rfl
  constructor
  · rintro ⟨D,hD,hDF,h⟩
    refine ⟨⟨f ⁻¹' D,hD.preimage hi,?_⟩⟩
    intro T
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨S,hS,hST⟩ := h (f T) T.property ε hε
    have hh : dist (⟨⟨S⟩,hDF hS⟩ : OrbitMetricFamily F) T < ε := hST
    exact ⟨⟨⟨S⟩,hDF hS⟩,hS,(dist_comm _ _).trans_lt hh⟩
  · rintro ⟨D,hD,h⟩
    refine ⟨f '' D,hD.image _,by rintro _ ⟨S,_,rfl⟩; exact S.property,?_⟩
    intro T hT ε hε
    let t : OrbitMetricFamily F := ⟨⟨T⟩,hT⟩
    obtain ⟨s,hs,hst⟩ := Metric.mem_closure_iff.mp (h t) ε hε
    refine ⟨f s,⟨s,hs,rfl⟩,?_⟩
    have hs' : dist s t < ε := (dist_comm _ _).trans_lt hst
    exact hs'

#print axioms orbitSeparable_iff_metric_separable
#print axioms orbitDelta_sup_inf_formula
#print axioms orbitDelta_eq_zero_iff
end
end IU.CompactDynamics
