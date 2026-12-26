import KoebeWork.SepSector
import KoebeWork.SepGeometry

/-! Global disk separation from local tangencies and the signed orientations of the
triangular faces. No initial injectivity of the developed centers is required. -/
namespace PlanarHost.PackingData
open SimpleGraph Filter
open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V} {a b c : V}

namespace Sep
variable {P : PackingData G a b c} {x y r : V → ℝ}

private theorem covered [Finite V] (ho : Oriented P x y) (hg : Generic G x y)
    {i : V} (hs : Safe P x y i) (h : ¬ P.Boundary i ∨ Inside a b c x y) :
    ∃ j k, P.t i j k ∧ Covers x y i j k := by
  obtain ⟨j,k,ht,ha,h₁,h₂⟩ := sector ho hg i h
  exact ⟨j,k,ht,h₁,hs j k ht ha h₁ h₂,h₂⟩

private theorem common_forces_edge [Finite V]
    (ho : Oriented P x y) (hg : Generic G x y)
    {i j : V} (hi : Safe P x y i) (hj : Safe P x y j)
    (hint : ¬ P.Boundary i) (hne : i ≠ j) : G.Adj i j := by
  let := Fintype.ofFinite V
  obtain ⟨k,l,h,w⟩ := covered ho hg hi (.inl hint)
  have inside := inside_of_weight ho hg (covers_weight h w)
  obtain ⟨m,n,h',w'⟩ := covered ho hg hj (.inr inside)
  exact covers_adj ho hg h h' w w' hne

private theorem boundary_pair {i j : V} (h : P.Boundary i) (h' : P.Boundary j)
    (hne : i ≠ j) : G.Adj i j := by
  have hab := P.edge _ _ _ P.outer
  have hbc := P.edge _ _ _ (P.cyclic _ _ _ P.outer)
  have hca := P.edge _ _ _ (P.cyclic _ _ _ (P.cyclic _ _ _ P.outer))
  rcases h with rfl|rfl|rfl <;> rcases h' with rfl|rfl|rfl <;>
    first | contradiction | assumption | (apply Adj.symm; assumption)

theorem disks [Finite V] (hr : ∀ i, 0 < r i) (he : Tangent G x y r) (ho : Oriented P x y)
    {i j : V} (hne : i ≠ j) (hi : (x i)^2+(y i)^2 ≤ (r i)^2)
    (hj : (x j)^2+(y j)^2 ≤ (r j)^2) : G.Adj i j := by
  obtain ⟨t,hg,si,sj⟩ := ((generic_near hr he).and
    ((safe_near P hr he i hi).and (safe_near P hr he j hj))).exists
  have h := ho.shifted t (t^2)
  by_cases u : P.Boundary i
  · by_cases v : P.Boundary j
    · exact boundary_pair u v hne
    · exact (common_forces_edge h hg sj si v hne.symm).symm
  · exact common_forces_edge h hg si sj u hne

end Sep

/-- Disks at distinct nonadjacent vertices are strictly separated. This also
excludes spurious tangencies and coincident centers. -/
theorem separation [Finite V] (P : PackingData G a b c) (x y r : V → ℝ)
    (hr : ∀ i, 0 < r i)
    (he : ∀ i j, G.Adj i j → (x i-x j)^2+(y i-y j)^2 = (r i+r j)^2)
    (hor : ∀ i j k, P.t i j k →
      (P.Outer i j k → (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i) < 0) ∧
      (¬ P.Outer i j k → 0 < (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)))
    {i j : V} (hne : i ≠ j) (hn : ¬ G.Adj i j) :
    (r i+r j)^2 < (x i-x j)^2+(y i-y j)^2 := by
  by_contra! h
  obtain ⟨u,v,h₁,h₂⟩ := Sep.shared hr h
  exact hn (Sep.disks hr (Sep.Tangent.shifted he u v) (Sep.Oriented.shifted hor u v) hne h₁ h₂)

end PlanarHost.PackingData
