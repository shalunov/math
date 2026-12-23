module
public import JointGroupsCyclicFormExact

@[expose] public section
open scoped DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def sumCyclicEquivProd {I J : Type u} (n : I → ℕ) (m : J → ℕ) :
    (⨁ i : I ⊕ J, IntCyclic (Sum.elim n m i)) ≃+
    (⨁ i : I, IntCyclic (n i)) × (⨁ j : J, IntCyclic (m j)) := by
  classical
  let A := (⨁ i : I, IntCyclic (n i))
  let B := (⨁ j : J, IntCyclic (m j))
  let C := (⨁ i : I ⊕ J, IntCyclic (Sum.elim n m i))
  let l : A →+ C := DirectSum.toAddMonoid
    (fun i => DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (Sum.inl i))
  let r : B →+ C := DirectSum.toAddMonoid
    (fun j => DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (Sum.inr j))
  let d (i : I ⊕ J) : IntCyclic (Sum.elim n m i) →+ A × B :=
    match i with
    | Sum.inl j => (AddMonoidHom.inl A B).comp (DirectSum.of (fun i => IntCyclic (n i)) j)
    | Sum.inr j => (AddMonoidHom.inr A B).comp (DirectSum.of (fun j => IntCyclic (m j)) j)
  let f : C →+ (A × B) := DirectSum.toAddMonoid d
  have h₁ : f.comp l = AddMonoidHom.inl A B := by
    apply DirectSum.addHom_ext
    intro j y
    change f (l (DirectSum.of (fun i => IntCyclic (n i)) j y)) = _
    rw [show l (DirectSum.of (fun i => IntCyclic (n i)) j y) =
      DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (.inl j) y from DirectSum.toAddMonoid_of _ _ _]
    change DirectSum.toAddMonoid d (DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (.inl j) y) = _
    exact DirectSum.toAddMonoid_of d (Sum.inl j) y
  have h₂ : f.comp r = AddMonoidHom.inr A B := by
    apply DirectSum.addHom_ext
    intro j y
    change f (r (DirectSum.of (fun i => IntCyclic (m i)) j y)) = _
    rw [show r (DirectSum.of (fun i => IntCyclic (m i)) j y) =
      DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (.inr j) y from DirectSum.toAddMonoid_of _ _ _]
    change DirectSum.toAddMonoid d (DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (.inr j) y) = _
    exact DirectSum.toAddMonoid_of d (Sum.inr j) y
  let g := l.coprod r
  have hleft : g.comp f = AddMonoidHom.id C := by
    apply DirectSum.addHom_ext
    intro i y
    change g (DirectSum.toAddMonoid d (DirectSum.of _ i y)) = _
    rw [DirectSum.toAddMonoid_of]
    cases i with
    | inl i =>
      change l (DirectSum.of (fun j => IntCyclic (n j)) i y) + r 0 =
        DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (.inl i) y
      rw [map_zero,add_zero]
      exact DirectSum.toAddMonoid_of _ _ _
    | inr i =>
      change l 0 + r (DirectSum.of (fun j => IntCyclic (m j)) i y) =
        DirectSum.of (fun k => IntCyclic (Sum.elim n m k)) (.inr i) y
      rw [map_zero,zero_add]
      exact DirectSum.toAddMonoid_of _ _ _
  exact { f with
    invFun := g
    left_inv := DFunLike.congr_fun hleft
    right_inv := fun (u,v) => by
      change f (l u + r v) = (u,v)
      rw [map_add,show f (l u) = (u,0) from DFunLike.congr_fun h₁ u,
        show f (r v) = (0,v) from DFunLike.congr_fun h₂ v]
      simp }

#print axioms sumCyclicEquivProd
end
end IU.Root.Ch17.JointGroups
