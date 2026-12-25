import IU1853SynchronizedGraft

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- The next approximation adds exactly the entire next binary level. -/
theorem approx_front (T : Tree) (n : ℕ) :
    approx (n+1) T = approx n T ∪ range (fun i : Front n => T.val i.val) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (show x.length < n+1 from hx)) with h | h
    · exact Or.inl ⟨x,h,rfl⟩
    · exact Or.inr ⟨⟨x,h⟩,rfl⟩
  · rintro _ (⟨x,hx,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨x,Nat.lt_succ_of_lt hx,rfl⟩
    · exact ⟨i.val,i.property.trans_lt (Nat.lt_succ_self n),rfl⟩

/-- Graft the full cone above each specified word. The common word
length synchronizes the cones at every subsequent level. -/
theorem realize_front {n k : ℕ} (T : Tree) (w : Front n → BinNode)
    (hw : ∀ i, (w i).length = k) :
    ∃ R : Tree, Refines n R T ∧ ∀ i : Front n, R.val i.val = T.val (i.val ++ w i) := by
  let l (m : ℕ) := k + m
  have hl : StrictMono l := fun _ _ h => Nat.add_lt_add_left h k
  have hstrong (i : Front n) : StrongBinary (fun x => w i ++ x) := by
    have he (x : BinNode) : (w i ++ x).length = l x.length := by
      rw [List.length_append,hw]
    have hc (x : BinNode) (b : Bool) : w i ++ x ++ [b] <+: w i ++ (x ++ [b]) := by
      rw [List.append_assoc]
    obtain ⟨hi,hp⟩ := strong_from_children (φ := fun x => w i ++ x) hl he hc
    exact ⟨hi,hp,l,hl,he⟩
  let D (i : Front n) : Tree := ⟨fun x => w i ++ x,hstrong i⟩
  have hd : Synchronized D := by
    intro i j m
    simp only [height,D,List.length_append,hw]
  refine ⟨graft T hd,graft_refines T hd,?_⟩
  intro i
  simpa only [D,List.append_nil] using graft_cone T hd i []

#print axioms approx_front
#print axioms realize_front

end InvariantsUniversality.Return.CountableSeparation.Milliken
