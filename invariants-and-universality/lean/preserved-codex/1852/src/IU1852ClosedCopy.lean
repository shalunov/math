import IU1852ActualCoherentBaireBranches

open Set Filter Function TopologicalSpace Topology
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation
namespace ActualHurewiczNode

variable {P : Set Cantor} {Φ : BaireCode → Cantor}

/-- A limit in P differs from the exterior point in some coordinate.
Only finitely many windows can then meet its coordinate neighborhood.
Their union is closed, and disjointness singles out one child. -/
theorem Split.eventually_one_child {N : ActualHurewiczNode P Φ} (S : Split N)
    {d : ℕ → ℕ} {g : ℕ → Cantor} {p : Cantor} (hp : p ∈ P)
    (hg : Tendsto g atTop (𝓝 p)) (hw : ∀ᶠ m in atTop, g m ∈ S.window (d m)) :
    ∃ i, ∀ᶠ m in atTop, d m = i := by
  have ne : p ≠ S.exterior := fun e => S.outside (e ▸ hp)
  obtain ⟨k,hk⟩ : ∃ k, p k ≠ S.exterior k := by
    by_contra! h
    exact ne (funext h)
  have hcoord : ∀ᶠ m in atTop, g m ∈ coordCylinder k (p k) :=
    hg.eventually_mem ((isClopen_coordCylinder k (p k)).isOpen.mem_nhds rfl)
  let F := ⋃ i ∈ {j : ℕ | j ≤ k}, S.window i
  have hclosed : IsClosed F :=
    (finite_le_nat k).isClosed_biUnion (fun i _ => (S.clopen i).isClosed)
  have inside : ∀ᶠ m in atTop, g m ∈ F := by
    filter_upwards [hw,hcoord] with m hm hmk
    have hle : d m ≤ k := by
      by_contra! hlt
      exact hk ((show g m k = p k from hmk).symm.trans (S.near (d m) hm k hlt))
    exact mem_iUnion.2 ⟨d m,mem_iUnion.2 ⟨hle,hm⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.1 (hclosed.mem_of_tendsto hg inside)
  obtain ⟨_,hpi⟩ := mem_iUnion.1 hi
  refine ⟨i,?_⟩
  filter_upwards [hw,hg.eventually_mem ((S.clopen i).isOpen.mem_nhds hpi)] with m hm hmi
  by_contra hn
  exact Set.disjoint_left.1 (S.disjoint hn) hm hmi

variable (D : (N : ActualHurewiczNode P Φ) → Split N) (R : ActualHurewiczNode P Φ)
    (hRange : range Φ = P)

/-- Inductively the previous child choices stabilize. At that node
the next choice also stabilizes, giving a limit in Baire space. -/
theorem branch_sequence_lifts {x : ℕ → BaireCode} {p : P}
    (ht : Tendsto (fun m => branchInP D R hRange (x m)) atTop (𝓝 p)) :
    ∃ a, Tendsto x atTop (𝓝 a) := by
  have hg : Tendsto (fun m => (branchInP D R hRange (x m)).val) atTop (𝓝 p.val) :=
    (continuous_subtype_val.tendsto p).comp ht
  have stabilizes (i : ℕ) : ∃ j, ∀ᶠ m in atTop, x m i = j := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      choose d hd using (fun j : Fin i => ih j.val j.isLt)
      let s : BaireWord := ⟨i,d⟩
      have hall : ∀ᶠ m in atTop, ∀ j : Fin i, x m j.val = d j :=
        eventually_all.2 hd
      have he : ∀ᶠ m in atTop,
          nodeAlong D R (x m) i = nodeAlong D R s.extend i := by
        filter_upwards [hall] with m hm
        exact nodeAlong_congr D R i (fun j => (hm j).trans (s.extend_mem j).symm)
      apply (D (nodeAlong D R s.extend i)).eventually_one_child p.property hg
      filter_upwards [he] with m hm
      rw [← hm]
      exact branchInP_mem_window D R hRange (x m) i
  choose a ha using stabilizes
  refine ⟨a,tendsto_pi_nhds.2 fun i => ?_⟩
  exact tendsto_const_nhds.congr' ((ha i).mono (fun _ h => h.symm))

/-- The branch map sends closed sets to sets closed in the subtype P.
In particular, its range is relatively closed there. -/
theorem branchInP_isClosedEmbedding (hCont : Continuous Φ) :
    IsClosedEmbedding (branchInP D R hRange) := by
  have hc := branchInP_continuous D R hRange hCont
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap hc
    (branchInP_injective D R hRange) ?_
  intro A hA
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.1 hp
  choose x hx hxy using hy
  have hbranch : Tendsto (fun m => branchInP D R hRange (x m)) atTop (𝓝 p) :=
    ht.congr' (Eventually.of_forall fun m => (hxy m).symm)
  obtain ⟨a,ha⟩ := branch_sequence_lifts D R hRange hbranch
  exact ⟨a,hA.mem_of_tendsto ha (Eventually.of_forall hx),
    tendsto_nhds_unique ((hc.tendsto a).comp ha) hbranch⟩

end ActualHurewiczNode

/-- The whole nonsmall image supplies the root. All further nodes
come from nonsmall subcylinders of the fixed surjection. -/
theorem actual_relatively_closed_baire_copy {P K : Set Cantor}
    (hK : IsClosed K) (hPK : P ⊆ K) {Φ : BaireCode → Cantor}
    (hCont : Continuous Φ) (hRange : range Φ = P) (hLarge : ¬ SmallIn P P) :
    ∃ f : BaireCode → P, IsClosedEmbedding f := by
  let D := ActualHurewiczNode.split hK hPK hCont hRange
  let R := ActualHurewiczNode.root hRange hLarge
  exact ⟨_,ActualHurewiczNode.branchInP_isClosedEmbedding D R hRange hCont⟩

#print axioms ActualHurewiczNode.Split.eventually_one_child
#print axioms ActualHurewiczNode.branch_sequence_lifts
#print axioms ActualHurewiczNode.branchInP_isClosedEmbedding
#print axioms actual_relatively_closed_baire_copy

end InvariantsUniversality.Return.CountableSeparation
