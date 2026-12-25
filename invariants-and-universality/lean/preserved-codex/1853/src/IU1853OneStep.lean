import IU1853FrontProjection
import IU1853FrontRealization

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

variable {n : ℕ}

def nextApprox (T : Tree) (v : Front n → BinNode) : Set BinNode :=
  approx n T ∪ range (fun i : Front n => T.val (i.val ++ v i))

/-- Todorcevic (6.5)–(6.8). The possible next approximations to
infinite refinements of the graft are exactly its level products.
Both sides allow every choice of the common level. -/
theorem next_approximations_eq_product (T : Tree) {D : Front n → Tree}
    (hd : Synchronized D) (a : Set BinNode) :
    (∃ U : Tree, Refines n U (graft T hd) ∧ approx (n+1) U = a) ↔
      ∃ (k : ℕ) (w : Front n → BinNode), (∀ i, (w i).length = k) ∧
        nextApprox T (fun i => (D i).val (w i)) = a := by
  constructor
  · rintro ⟨U,hU,rfl⟩
    obtain ⟨k,w,hw,he⟩ := project_graft_front hd hU
    refine ⟨k,w,hw,?_⟩
    rw [approx_front, (hU.trans (graft_refines T hd)).2.approx_eq]
    unfold nextApprox
    exact congrArg (fun g => approx n T ∪ range g) (funext he).symm
  · rintro ⟨k,w,hw,rfl⟩
    obtain ⟨U,hU,he⟩ := realize_front (graft T hd) w hw
    refine ⟨U,hU,?_⟩
    rw [approx_front, (hU.trans (graft_refines T hd)).2.approx_eq]
    unfold nextApprox
    exact congrArg (fun g => approx n T ∪ range g)
      (funext fun i => (he i).trans (graft_cone T hd i (w i)))

/-- The product test for a single prescribed piece of a partition.
No matrix or homogeneous product is postulated. -/
theorem one_step_iff_level_product (T : Tree) {D : Front n → Tree} (hd : Synchronized D)
    (O : Set (Set BinNode)) :
    (∀ U : Tree, Refines n U (graft T hd) → approx (n+1) U ∈ O) ↔
      ∀ (k : ℕ) (w : Front n → BinNode), (∀ i, (w i).length = k) →
        nextApprox T (fun i => (D i).val (w i)) ∈ O := by
  constructor
  · intro h k w hw
    obtain ⟨U,hU,he⟩ := (next_approximations_eq_product T hd _).2 ⟨k,w,hw,rfl⟩
    exact he ▸ h U hU
  · intro h U hU
    obtain ⟨k,w,hw,he⟩ := (next_approximations_eq_product T hd _).1 ⟨U,hU,rfl⟩
    exact he ▸ h k w hw

#print axioms next_approximations_eq_product
#print axioms one_step_iff_level_product

end InvariantsUniversality.Return.CountableSeparation.Milliken
