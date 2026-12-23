module
public import OmittedGroupLocalFiniteExact
public import BinaryHostOmissionExact

@[expose] public section
universe u

namespace InvariantsUniversality.OmittedGroup
open IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical
noncomputable section

abbrev GraphPair {V : Type u} (p : ℕ) (G : SimpleGraph V) := unitComm p G.Adj

def rowPoint {V : Type u} {p : ℕ} (t : PrimePair V p) (x : V) : PairingGroup t :=
  ⟨primeUnit p x, 0, 0⟩

def colPoint {V : Type u} {p : ℕ} (t : PrimePair V p) (x : V) : PairingGroup t :=
  ⟨0, primeUnit p x, 0⟩

theorem graph_cross_commutator {V : Type u} (p : ℕ) (G : SimpleGraph V) (x y : V) :
    ⁅rowPoint (GraphPair p G) x, colPoint (GraphPair p G) y⁆ =
      if G.Adj x y then distinguished (GraphPair p G) else 1 := by
  rw [PairingGroup.commutator_coordinates]
  change (⟨0, 0, unitComm p G.Adj (primeUnit p x) (primeUnit p y) -
    unitComm p G.Adj 0 0⟩ : PairingGroup (GraphPair p G)) = _
  rw [unitComm_basis, map_zero]
  rw [sub_zero]
  split_ifs <;> rfl

theorem rows_commute {V : Type u} {p : ℕ} (t : PrimePair V p) (x y : V) :
    Commute (rowPoint t x) (rowPoint t y) := by
  apply commutatorElement_eq_one_iff_commute.mp
  rw [PairingGroup.commutator_coordinates]
  change (⟨0, 0, t (primeUnit p x) 0 - t (primeUnit p y) 0⟩ : PairingGroup t) = ⟨0, 0, 0⟩
  simp

theorem cols_commute {V : Type u} {p : ℕ} (t : PrimePair V p) (x y : V) :
    Commute (colPoint t x) (colPoint t y) := by
  apply commutatorElement_eq_one_iff_commute.mp
  rw [PairingGroup.commutator_coordinates]
  change (⟨0, 0, t 0 (primeUnit p y) - t 0 (primeUnit p x)⟩ : PairingGroup t) = ⟨0, 0, 0⟩
  rw [map_zero]
  rfl

def graphPoint {V : Type u} {G : SimpleGraph V} (p : ℕ) (c : G.Coloring (Fin 2))
    (x : V) : PairingGroup (GraphPair p G) :=
  if c x = 0 then rowPoint (GraphPair p G) x else colPoint (GraphPair p G) x

theorem graph_cross_read {V T : Type u} [Group T] {p : ℕ} (G : SimpleGraph V)
    (f : PairingGroup (GraphPair p G) →* T)
    (hz : f (distinguished (GraphPair p G)) ≠ 1) (x y : V) :
    ¬ Commute (f (rowPoint (GraphPair p G) x)) (f (colPoint (GraphPair p G) y)) ↔ G.Adj x y := by
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, graph_cross_commutator]
  by_cases h : G.Adj x y
  · simp [h, hz]
  · simp [h]

theorem graph_read_through_retaining_hom {V T : Type u} [Group T] {p : ℕ}
    {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    (f : PairingGroup (GraphPair p G) →* T)
    (hz : f (distinguished (GraphPair p G)) ≠ 1) (x y : V) :
    ¬ Commute (f (graphPoint p c x)) (f (graphPoint p c y)) ↔ G.Adj x y := by
  by_cases hx : c x = 0 <;> by_cases hy : c y = 0
  · have he : c x = c y := hx.trans hy.symm
    simp only [graphPoint, hx, hy, ite_true]
    exact iff_of_false (not_not_intro ((rows_commute _ x y).map f)) (fun h => c.valid h he)
  · simpa only [graphPoint, hx, hy, ite_true, ite_false] using graph_cross_read G f hz x y
  · simp only [graphPoint, hx, hy, ite_true, ite_false]
    have hc : Commute (f (colPoint (GraphPair p G) x)) (f (rowPoint (GraphPair p G) y)) ↔
        Commute (f (rowPoint (GraphPair p G) y)) (f (colPoint (GraphPair p G) x)) :=
      ⟨Commute.symm, Commute.symm⟩
    rw [hc, graph_cross_read G f hz y x]
    exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
  · have he : c x = c y := by
      have hxx : (c x).val ≠ 0 := fun h => hx (Fin.ext h)
      have hyy : (c y).val ≠ 0 := fun h => hy (Fin.ext h)
      apply Fin.ext
      omega
    simp only [graphPoint, hx, hy, ite_false]
    exact iff_of_false (not_not_intro ((cols_commute _ x y).map f)) (fun h => c.valid h he)

end
end InvariantsUniversality.OmittedGroup

#print axioms InvariantsUniversality.OmittedGroup.graph_read_through_retaining_hom
