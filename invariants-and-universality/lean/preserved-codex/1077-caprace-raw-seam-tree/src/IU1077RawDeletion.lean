import IU1077RawInsertion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing
variable {G : Type} [Group G] {f : E →* G}
namespace Raw
variable {L p q : List (Port f)} {a b c : Port f} {i j k l : ℕ}

def rebuild (p q : List (Port f)) (a : Port f) :
    Option (Vertex (p ++ q)) → Vertex (p ++ a :: mate a :: q)
  | none => leaf p q a
  | some x => insert p q a x


theorem remove_leaf (h : Stitched f (p ++ q)) (hf : Fresh p q a) :
    remove h hf (leaf p q a) = none := by
  rw [leaf,remove_corner h hf (second p q a).lt.le]
  simp [pop]

theorem remove_insert (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    (x : Vertex (p ++ q)) : remove h hf (insert p q a x) = some x := by
  obtain ⟨i,hi,rfl⟩ := represent x
  have le : skipTwo p.length i ≤ (p ++ a :: mate a :: q).length := by
    simp only [List.length_append,List.length_cons,skipTwo] at hi ⊢
    split <;> omega
  rw [insert_corner a hi,push_start,remove_corner h hf le,pop_start]

theorem rebuild_remove (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    (x : Vertex (p ++ a :: mate a :: q)) : rebuild p q a (remove h hf x) = x := by
  obtain ⟨i,hi,rfl⟩ := represent x
  rw [remove_corner h hf hi,pop]
  split
  · rename_i e
    subst i
    rfl
  rename_i ne
  have le : eraseTwo p.length i ≤ (p ++ q).length := by
    simp only [List.length_append,List.length_cons,eraseTwo] at hi ⊢
    split <;> omega
  rw [rebuild,insert_corner a le]
  by_cases before : i ≤ p.length
  · simp only [push,widen,eraseTwo,ite_eq_left before]
  rw [push_start,show skipTwo p.length (eraseTwo p.length i) = i by
    unfold skipTwo eraseTwo; split_ifs <;> omega]

/-- Literal vertex isomorphism after insertion anywhere, including the empty contour. -/
def prune (h : Stitched f (p ++ q)) (hf : Fresh p q a) :
    Vertex (p ++ a :: mate a :: q) ≃ Option (Vertex (p ++ q)) where
  toFun := remove h hf
  invFun := rebuild p q a
  left_inv := rebuild_remove h hf
  right_inv x := by
    cases x with
    | none => exact remove_leaf h hf
    | some y => exact remove_insert h hf y

theorem insert_injective (h : Stitched f (p ++ q)) (hf : Fresh p q a) :
    Function.Injective (insert p q a) := by
  intro x y he
  have eq := congrArg (remove h hf) he
  rwa [remove_insert,remove_insert,Option.some.injEq] at eq

theorem leaf_new (h : Stitched f (p ++ q)) (hf : Fresh p q a) (x : Vertex (p ++ q)) :
    leaf p q a ≠ insert p q a x := by
  intro e
  have eq := congrArg (remove h hf) e
  rw [remove_leaf,remove_insert] at eq
  contradiction

theorem leaf_or_old (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    (x : Vertex (p ++ a :: mate a :: q)) :
    x = leaf p q a ∨ ∃ y, x = insert p q a y := by
  have he := (rebuild_remove h hf x).symm
  cases h' : remove h hf x with
  | none => rw [h'] at he; exact .inl he
  | some y => rw [h'] at he; exact .inr ⟨y,he⟩

/-- All equalities of cuts, including the repeated final cut, are computed
by deleting the two ports. Only the middle corner has value none. -/
theorem corner_iff (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    (hi : i ≤ (p ++ a :: mate a :: q).length) (hj : j ≤ (p ++ a :: mate a :: q).length) :
    corner (p ++ a :: mate a :: q) i = corner (p ++ a :: mate a :: q) j ↔
    pop p q i = pop p q j := by
  rw [← (prune h hf).injective.eq_iff]
  exact (congrArg₂ Eq (remove_corner h hf hi) (remove_corner h hf hj)).to_iff

theorem middle_iff (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    (hi : i ≤ (p ++ a :: mate a :: q).length) :
    corner (p ++ a :: mate a :: q) i = leaf p q a ↔ i = p.length + 1 := by
  rw [← (prune h hf).injective.eq_iff]
  change remove h hf (corner (p ++ a :: mate a :: q) i) = remove h hf (leaf p q a) ↔ _
  rw [remove_corner h hf hi,remove_leaf,pop]
  by_cases he : i = p.length+1 <;> simp [he]

theorem remaining_iff (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    (hi : i ≤ (p ++ a :: mate a :: q).length) (hj : j ≤ (p ++ a :: mate a :: q).length)
    (ni : i ≠ p.length+1) (nj : j ≠ p.length+1) :
    corner (p ++ a :: mate a :: q) i = corner (p ++ a :: mate a :: q) j ↔
    corner (p ++ q) (eraseTwo p.length i) = corner (p ++ q) (eraseTwo p.length j) := by
  rw [corner_iff h hf hi hj,pop,pop,ite_eq_right ni,ite_eq_right nj,Option.some.injEq]

/-- End insertion glues the cut just before the new pair back to the base. -/
theorem append_split (p : List (Port f)) (a : Port f) :
    corner (p ++ [a,mate a]) p.length = corner (p ++ [a,mate a]) 0 := by
  rw [split_corner p [] a]
  simpa only [List.length_append,List.length_cons,List.length_nil,zero_add] using
    wrap (p ++ [a,mate a])

end Raw
end IU1077.Cap.Development.Incidence.Sewing
