module

public import FirstThinnedDegreeCap
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root

noncomputable section
variable {N V : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) {G : SimpleGraph V} (e : G ↪g D.graph)

private def finiteBall (H : SimpleGraph V) (x : V) : ℕ → Set V
  | 0 => {x}
  | n+1 => finiteBall H x n ∪ ⋃ y : finiteBall H x n, H.neighborSet y.val

private theorem finiteBall_size (H : SimpleGraph V) (x : V) {r : Cardinal.{u}} (hr : ℵ₀ ≤ r)
    (hDeg : ∀ y, valency H y ≤ r) (n : ℕ) :
    Cardinal.mk (finiteBall H x n) ≤ r := by
  induction n with
  | zero => exact (Cardinal.mk_singleton x).trans_le (Cardinal.one_le_aleph0.trans hr)
  | succ n ih =>
    have hs : Cardinal.mk (⋃ y : finiteBall H x n, H.neighborSet y.val) ≤ r :=
      ((Cardinal.mk_iUnion_le _).trans (mul_le_mul' ih (ciSup_le' fun y => hDeg y.val))).trans_eq
        (Cardinal.mul_eq_self hr)
    exact (Cardinal.mk_union_le _ _).trans ((add_le_add ih hs).trans_eq (Cardinal.add_eq_self hr))

/-- A component of a locally cardinal-r-bounded graph has at most r
vertices, by the union of its finite balls. r is arbitrary infinite. -/
theorem reachable_set_mk_le (H : SimpleGraph V) (x : V) {r : Cardinal.{u}} (hr : ℵ₀ ≤ r)
    (hDeg : ∀ y, valency H y ≤ r) :
    Cardinal.mk {y | H.Reachable x y} ≤ r := by
  have hSub : {y | H.Reachable x y} ⊆ ⋃ n : ULift.{u} ℕ, finiteBall H x n.down := by
    intro y h
    have h' := (SimpleGraph.reachable_iff_reflTransGen x y).mp h
    clear h
    induction h' with
    | refl =>
      exact Set.mem_iUnion.mpr ⟨ULift.up 0,Set.mem_singleton _⟩
    | tail _ hxy ih =>
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ih
      exact Set.mem_iUnion.mpr ⟨ULift.up (n.down+1),Or.inr (Set.mem_iUnion.mpr ⟨⟨_,hn⟩,hxy⟩)⟩
  exact ((Cardinal.mk_subtype_le_of_subset hSub).trans
    ((Cardinal.mk_iUnion_le _).trans (mul_le_mul' (by simpa using hr)
      (ciSup_le' fun n : ULift.{u} ℕ => finiteBall_size H x hr hDeg n.down)))).trans_eq
       (Cardinal.mul_eq_self hr)

def eligible (b r : Cardinal.{u}) (x : V) : Prop :=
  D.entry (e x) = b ∧ D.g (e x) ≤ r

/-- This graph restricts adjacency to precisely the same-entry vertices
under the given bound, using the full guest carrier for painless
component comparisons across equal entries. -/
def boundedEntryGraph (b r : Cardinal.{u}) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ eligible D e b r x ∧ eligible D e b r y
  symm.symm := by
    rintro x y ⟨h,hx,hy⟩
    exact ⟨G.symm.symm _ _ h,hy,hx⟩
  loopless.irrefl := by
    rintro x ⟨h,_,_⟩
    exact G.loopless.irrefl _ h

def guestComponent (b r : Cardinal.{u}) (x : V) : Set V :=
  {y | (boundedEntryGraph D e b r).Reachable x y}

def boundary (C : Set V) : Set V := ⋃ x : C, G.neighborSet x.val

theorem guestComponent_eligible {b r : Cardinal.{u}} {x y : V}
    (hx : eligible D e b r x) (hy : y ∈ guestComponent D e b r x) :
    eligible D e b r y := by
  have h := (SimpleGraph.reachable_iff_reflTransGen x y).mp hy
  induction h with
  | refl => exact hx
  | tail _ h _ => exact h.2.2

theorem guestComponent_equal_of_adj {b r : Cardinal.{u}} {x y : V}
    (hxy : G.Adj x y) (hx : eligible D e b r x) (hy : eligible D e b r y) :
    guestComponent D e b r x = guestComponent D e b r y := by
  have hR : (boundedEntryGraph D e b r).Reachable x y :=
    SimpleGraph.Adj.reachable ⟨hxy,hx,hy⟩
  ext z
  exact ⟨fun hz => hR.symm.trans hz,fun hz => hR.trans hz⟩

theorem guestComponent_card {b r : Cardinal.{u}} {x : V}
    (hr : ℵ₀ ≤ r) (hLabel : ∀ y, D.label (e y) = valency G y) :
    Cardinal.mk (guestComponent D e b r x) ≤ r := by
  apply reachable_set_mk_le _ _ hr
  intro y
  by_cases h : eligible D e b r y
  · have hD : valency G y ≤ r := (hLabel y).symm.trans_le ((le_max_right _ _).trans h.2)
    refine (Cardinal.mk_subtype_le_of_subset (p := fun z => (boundedEntryGraph D e b r).Adj y z)
      (q := fun z => G.Adj y z) fun _ h => h.1).trans hD
  · have hE : (boundedEntryGraph D e b r).neighborSet y = ∅ := by
      ext z
      exact ⟨fun hz => (h hz.2.1).elim,fun hz => (Set.notMem_empty _ hz).elim⟩
    change Cardinal.mk ((boundedEntryGraph D e b r).neighborSet y) ≤ r
    rw [hE]
    simp

/-- Full guest boundary, not merely the neighbors inside the low graph. -/
theorem guestComponent_boundary_card {b r : Cardinal.{u}} {x : V}
    (hr : ℵ₀ ≤ r) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hx : eligible D e b r x) :
    Cardinal.mk ↥(guestComponent D e b r x ∪ boundary (G := G) (guestComponent D e b r x)) ≤ r := by
  have hC := guestComponent_card D e (x := x) (b := b) hr hLabel
  have hD (y : guestComponent D e b r x) : valency G y.val ≤ r :=
    (hLabel y.val).symm.trans_le ((le_max_right _ _).trans (guestComponent_eligible D e hx y.property).2)
  have hB : Cardinal.mk (boundary (G := G) (guestComponent D e b r x)) ≤ r :=
    ((Cardinal.mk_iUnion_le _).trans (mul_le_mul' hC (ciSup_le' hD))).trans_eq (Cardinal.mul_eq_self hr)
  exact (Cardinal.mk_union_le (guestComponent D e b r x) (boundary (G := G) (guestComponent D e b r x))).trans
    ((add_le_add hC hB).trans_eq (Cardinal.add_eq_self hr))

end

#print axioms reachable_set_mk_le
#print axioms guestComponent_boundary_card
end IU.ValencyUpper

