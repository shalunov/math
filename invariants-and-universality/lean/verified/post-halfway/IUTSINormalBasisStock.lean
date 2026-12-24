import IUMarkedOrbitKechrisLouveauStock
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Quotient

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Filter Function Topology TopologicalSpace
open scoped Classical Topology

universe u
variable {G : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G]

/-- These are exactly the defining neighbourhood and metric hypotheses.
Completeness, where needed later, is not used in the local basis proof. -/
def HasOpenSubgroupBasis (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ 𝓝 (1 : G),∃ H : Subgroup G,IsOpen (H : Set G) ∧ (H : Set G) ⊆ U

def BiInvariantDist (G : Type u) [Group G] [Dist G] : Prop :=
  (∀ a b c : G,dist (a*b) (a*c)=dist b c) ∧
  (∀ a b c : G,dist (b*a) (c*a)=dist b c)

omit [IsTopologicalGroup G] in
theorem conj_mem_ball (hD : BiInvariantDist G) {ε : ℝ} {x : G}
    (hx : x∈Metric.ball (1:G) ε) (g : G) :
    g*x*g⁻¹∈Metric.ball (1:G) ε := by
  have he : dist (g*x*g⁻¹) 1=dist x 1 := by
    calc
      dist (g*x*g⁻¹) 1 = dist (g*x*g⁻¹) (g*1*g⁻¹) := by simp
      _ = dist (g*x) (g*1) := hD.2 _ _ _
      _ = dist x 1 := hD.1 _ _ _
  rwa [Metric.mem_ball,he]

theorem open_normal_subgroup_inside (hNA : HasOpenSubgroupBasis G)
    (hD : BiInvariantDist G) {U : Set G} (hU : U∈𝓝 (1:G)) :
    ∃ H : Subgroup G,H.Normal ∧ IsOpen (H : Set G) ∧ (H : Set G)⊆U := by
  obtain ⟨H,hHO,hHU⟩ := hNA U hU
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp (hHO.mem_nhds H.one_mem)
  let V := Metric.ball (1:G) ε
  let N : Subgroup G := Subgroup.normalClosure V
  have hVN : V ⊆ N := Subgroup.subset_normalClosure
  have hNH : N≤H := by
    change Subgroup.closure (Group.conjugatesOfSet V) ≤ H
    apply (Subgroup.closure_le H).mpr
    intro x hx
    obtain ⟨y,hy,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨c,rfl⟩ := isConj_iff.mp hc
    exact hB (conj_mem_ball hD hy c)
  exact ⟨N,inferInstanceAs ((Subgroup.normalClosure V).Normal),
    N.isOpen_of_mem_nhds (mem_of_superset (Metric.ball_mem_nhds _ hε) hVN),
    fun _ hx=>hHU (hNH hx)⟩

theorem countable_open_cosets [SecondCountableTopology G]
    (H : Subgroup G) (hH : IsOpen (H : Set G)) : Countable (G⧸H) := by
  obtain ⟨D,hD,hDense⟩ := exists_countable_dense G
  let : Countable D := hD.to_subtype
  let f : D→G⧸H := fun x=>QuotientGroup.mk x.val
  apply (show Surjective f from ?_).countable
  intro q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  let O : Set G := (fun x : G=>g⁻¹*x) ⁻¹' (H : Set G)
  have hO : IsOpen O := hH.preimage (continuous_const.mul continuous_id)
  have hg : g ∈ O := by simp [O]
  obtain ⟨x,hxD,hx⟩ := hDense.exists_mem_open hO ⟨g,hg⟩
  have hq : g⁻¹*x∈H := hx
  exact ⟨⟨x,hxD⟩,QuotientGroup.eq.mpr (by simpa only [mul_inv_rev,inv_inv] using H.inv_mem hq)⟩

theorem exists_open_normal_sequence (hNA : HasOpenSubgroupBasis G)
    (hD : BiInvariantDist G) :
    ∃ H : ℕ→Subgroup G, (∀ n,(H n).Normal) ∧
      (∀ n,IsOpen {g : G | g∈H n}) ∧ Antitone H ∧
      (∀ U∈𝓝 (1:G),∃ n,{g : G | g∈H n}⊆U) := by
  let ε (n : ℕ) : ℝ := (1/2)^n
  have ep (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  choose S hN hO hS using fun n=>
    open_normal_subgroup_inside hNA hD (Metric.ball_mem_nhds (1:G) (ep n))
  let H : ℕ→Subgroup G := Nat.rec (S 0) (fun n A=>A⊓S (n+1))
  have hNormal (n : ℕ) : (H n).Normal := by
    induction n with
    | zero => exact hN 0
    | succ n ih =>
      refine ⟨fun x hx g=>?_⟩
      change x∈H n ∧ x∈S (n+1) at hx
      exact ⟨ih.conj_mem _ hx.1 _,(hN (n+1)).conj_mem _ hx.2 _⟩
  have hOpen (n : ℕ) : IsOpen {g : G | g∈H n} := by
    induction n with
    | zero => exact hO 0
    | succ n ih => exact ih.inter (hO (n+1))
  have hSub (n : ℕ) : H n≤S n := by
    cases n with
    | zero => exact le_rfl
    | succ n=>exact inf_le_right
  refine ⟨H,hNormal,hOpen,antitone_nat_of_succ_le (fun _=>inf_le_left),?_⟩
  intro U hU
  obtain ⟨r,hr,hRU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr (show (1/2:ℝ)<1 by norm_num)
  exact ⟨n,fun x hx=>hRU (Metric.ball_subset_ball hn.le (hS n (hSub n hx)))⟩

end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.open_normal_subgroup_inside
#print axioms InvariantsUniversality.NonarchimedeanTSI.countable_open_cosets
#print axioms InvariantsUniversality.NonarchimedeanTSI.exists_open_normal_sequence
