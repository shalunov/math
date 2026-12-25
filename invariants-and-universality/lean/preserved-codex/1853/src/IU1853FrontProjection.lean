import IU1853SynchronizedGraft
import IU1853StrongFactor

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

variable {n : ℕ}

/-- An embedding fixing the first n levels puts each next address
above the corresponding successor cone, even with arbitrary level skips. -/
theorem next_node_prefix (R : Tree)
    (h : ∀ x : BinNode, x.length < n → R.val x = x) (i : Front n) :
    i.val <+: R.val i.val := by
  obtain ⟨x,hx⟩ := i
  change x <+: R.val x
  rcases List.eq_nil_or_concat' x with rfl | ⟨y,b,rfl⟩
  · exact List.nil_prefix
  · have hy : y.length < n := by simp only [List.length_append,List.length_singleton] at hx; omega
    have hd := R.property.2.1 y (y ++ [b]) b List.prefix_rfl
    rwa [h y hy] at hd

/-- Every refinement of an arbitrary stem is represented on its next
level by a simultaneous choice of one address at a common height in
each cone, including the empty-stem case. -/
theorem project_front {T U : Tree} (hu : Refines n U T) :
    ∃ (k : ℕ) (w : Front n → BinNode), (∀ i,(w i).length = k) ∧
      ∀ i : Front n, U.val i.val = T.val (i.val ++ w i) := by
  obtain ⟨R,rfl,hR⟩ := factor_refinement hu
  choose w hw using fun i : Front n => show ∃ y, i.val ++ y = R.val i.val from
    next_node_prefix R hR i
  refine ⟨height R n - n,w,?_,fun i => congrArg T.val (hw i).symm⟩
  intro i
  have h := congrArg List.length (hw i)
  rw [List.length_append,height_eq,i.property] at h
  omega

/-- The synchronized family supplies exactly the matrix coordinates
read at the first new level, for arbitrary infinite refinements. -/
theorem project_graft_front {T U : Tree} {D : Front n → Tree} (hd : Synchronized D)
    (hu : Refines n U (graft T hd)) :
    ∃ (k : ℕ) (w : Front n → BinNode), (∀ i,(w i).length = k) ∧
      ∀ i : Front n, U.val i.val = T.val (i.val ++ (D i).val (w i)) := by
  obtain ⟨k,w,hw,he⟩ := project_front hu
  exact ⟨k,w,hw,fun i => (he i).trans (graft_cone T hd i (w i))⟩

#print axioms next_node_prefix
#print axioms project_front
#print axioms project_graft_front

end InvariantsUniversality.Return.CountableSeparation.Milliken
