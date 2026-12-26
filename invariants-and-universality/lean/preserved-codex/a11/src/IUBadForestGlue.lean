import IUBadForestTree

/-! Re-rooting a labelled tree. The two reduced words seen from adjacent
roots differ by a single letter at the bottom of the reduction stack.
The two assignment tables agree on every instruction beyond that edge. -/

namespace IUA11.Shift
open Game

private theorem move_edge (i j : I) (v : Word) :
    push (v ++ [i]) j = push v j ++ [i] ∨ push v j = push (v ++ [i]) j ++ [i] := by
  cases v with
  | nil => by_cases e : i = j <;> simp [push,e]
  | cons k w => left; by_cases e : k = j <;> simp [push,e]

private theorem reduced_edge (i : I) (l : Word) :
    reduce (i :: l) = reduce l ++ [i] ∨ reduce l = reduce (i :: l) ++ [i] := by
  induction l using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton w j ih =>
    rw [← List.cons_append,reduce_snoc,reduce_snoc]
    rcases ih with h|h
    · rw [h]
      exact move_edge _ _ _
    · rw [h]
      exact (move_edge _ _ _).symm

private theorem first_letter (i k : I) (w : Word) (h : Reduced ((k :: w) ++ [i])) :
    ∃ j v, (k :: w).reverse = j :: v ∧ j ≠ i := by
  induction w generalizing k with
  | nil => exact ⟨k,[],rfl,(List.isChain_cons.mp h).1 i rfl⟩
  | cons j l ih =>
    obtain ⟨p,v,hv,hp⟩ := ih j h.tail
    exact ⟨p,v ++ [k],by rw [List.reverse_cons,hv,List.cons_append],hp⟩

private theorem paint_glue {x y : X} {i : I} {a b : Word → ℕ}
    (e : step x i (a [i]) = y)
    (tab : ∀ (j : I) (w : Word), j ≠ i → a (i :: j :: w) = b (j :: w))
    (w : Word) (h : Reduced (w ++ [i])) : paint x a (w ++ [i]) = paint y b w := by
  induction w with
  | nil => exact e
  | cons k w ih =>
    obtain ⟨j,v,hv,hj⟩ := first_letter i k w h
    have key : a ((k :: w) ++ [i]).reverse = b (k :: w).reverse := by
      rw [List.reverse_append,hv]
      exact tab _ _ hj
    rw [List.cons_append] at key
    rw [List.cons_append,paint_cons,paint_cons,ih h.tail,key]

theorem glue {x y : X} (hx : Rich x) (hy : Rich y) (i : I) (a b : Word → ℕ)
    (h1 : step x i (a [i]) = y) (h2 : step y i (b [i]) = x)
    (h3 : ∀ (j : I) (w : Word), j ≠ i → a (i :: j :: w) = b (j :: w))
    (h4 : ∀ (j : I) (w : Word), j ≠ i → b (i :: j :: w) = a (j :: w)) :
    shift i (build hx a) = build hy b := by
  apply Subtype.ext
  funext l
  change paint x a (reduce (i :: l)) = paint y b (reduce l)
  rcases reduced_edge i l with h|h
  · rw [h]
    exact paint_glue h1 h3 _ (h ▸ reduced (i :: l))
  · rw [h]
    exact (paint_glue h2 h4 _ (h ▸ reduced l)).symm

end IUA11.Shift
