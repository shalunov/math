import IU17141.Faces
import IU17141.Orientation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Euler's formula on connected plane graphs implies Hall's cardinality
condition for arbitrary finite sets of edges (planar-bounded-hosts.tex lines 102–106). -/

namespace PlanarHost

open SimpleGraph Finset
open scoped Classical

universe u
variable {V U : Type u} {G : SimpleGraph V}

/-- Counting dart occurrences includes both sides of a bridge. -/
theorem FaceSystem.count_le {H : SimpleGraph U} [Finite U] (F : FaceSystem H) :
    3 * F.count ≤ 2 * Nat.card H.edgeSet := by
  rw [← dart_card H, ← Nat.card_congr F.order, Nat.card_sigma]
  calc
    _ = ∑ _f : Fin F.count, 3 := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun f _ => by rw [Nat.card_fin]; exact F.ge f

private theorem connectedDarts {H : SimpleGraph U} [Finite U]
    (euler : 3 ≤ Nat.card U →
      ∃ F : FaceSystem H, Nat.card U + F.count = Nat.card H.edgeSet + 2) :
    Nat.card H.Dart ≤ Nat.card U * 6 := by
  by_cases h : 3 ≤ Nat.card U
  · obtain ⟨F, he⟩ := euler h
    have hc := F.count_le
    rw [dart_card]
    omega
  · calc
      _ ≤ Nat.card (U × U) := Nat.card_le_card_of_injective _ Dart.toProd_injective
      _ = Nat.card U * Nat.card U := Nat.card_prod _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem finiteEdges {H : SimpleGraph U} [Finite U]
    (small : ∀ c : H.ConnectedComponent, Nat.card c.toSimpleGraph.Dart ≤ Nat.card c * 6) :
    Nat.card H.edgeSet ≤ Nat.card U * 3 := by
  let := Fintype.ofFinite U
  let := Fintype.ofFinite H.ConnectedComponent
  let part : H.Dart → Σ c : H.ConnectedComponent, c.toSimpleGraph.Dart :=
    fun d => ⟨H.connectedComponentMk d.fst, ⟨(⟨d.fst, rfl⟩,
      ⟨d.snd, ConnectedComponent.connectedComponentMk_eq_of_adj d.adj.symm⟩), d.adj⟩⟩
  have inj : Function.Injective part := by
    intro d e h
    exact Dart.ext d e (congrArg
      (fun t : Σ c : H.ConnectedComponent, c.toSimpleGraph.Dart => (t.2.fst.val, t.2.snd.val)) h)
  have verts : (∑ c : H.ConnectedComponent, Nat.card c) = Nat.card U := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv H.connectedComponentMk)
  have total : Nat.card H.Dart ≤ Nat.card U * 6 := by
    refine (Nat.card_le_card_of_injective part inj).trans ?_
    rw [Nat.card_sigma, ← verts, sum_mul]
    exact sum_le_sum fun c _ => small c
  rw [dart_card] at total
  omega

/-- Every selected edge lies in the induced graph on the endpoints. -/
private theorem edgeCover (E : Finset G.edgeSet) :
    E.card ≤ Nat.card (G.induce (ends E : Set V)).edgeSet := by
  let X := (ends E : Set V)
  let f : G.induce X ↪g G := Embedding.induce X
  rw [Nat.card_eq_fintype_card, ← card_univ]
  apply card_le_card_of_surjOn f.mapEdgeSet
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro hE
    have both (z : V) (hz : z ∈ s(x,y)) : z ∈ X :=
      mem_biUnion.mpr ⟨⟨s(x,y), he⟩, hE, Sym2.mem_toFinset.mpr hz⟩
    let a : X := ⟨x, both x (Sym2.mem_iff.mpr (.inl rfl))⟩
    let b : X := ⟨y, both y (Sym2.mem_iff.mpr (.inr rfl))⟩
    exact ⟨⟨s(a,b), he⟩, mem_univ _, rfl⟩

/-- Euler's formula is needed only on finite connected subgraphs of order
at least three. The guest itself may be disconnected and infinite. -/
theorem eulerSparse
    (h : ∀ {U : Type u} [Finite U] (H : SimpleGraph U), Ordinary H G → H.Connected →
      3 ≤ Nat.card U → ∃ F : FaceSystem H, Nat.card U + F.count = Nat.card H.edgeSet + 2) :
    Sparse G 3 := by
  intro E
  let X := (ends E : Set V)
  let H := G.induce X
  have cardX : Nat.card X = (ends E).card := by simp [X]
  refine (edgeCover E).trans ?_
  rw [← cardX]
  apply finiteEdges (H := H)
  intro c
  apply connectedDarts
  let f : c.toSimpleGraph ↪g G :=
    (Embedding.induce c.supp).trans (Embedding.induce X)
  exact h c.toSimpleGraph ⟨f.toEmbedding, fun _ _ hxy => f.map_rel_iff.mpr hxy⟩
    c.connected_toSimpleGraph

end PlanarHost
