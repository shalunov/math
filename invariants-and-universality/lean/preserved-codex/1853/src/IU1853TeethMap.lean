import IU1853BinaryTypes

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation

/-- Encode each natural k by the block i followed by k zeroes and a one. -/
def teethMap (i : Bool) (s : List ℕ) : BinNode :=
  s.flatMap (fun k => i :: (List.replicate k false ++ [true]))

theorem teethMap_nil (i : Bool) : teethMap i [] = [] := rfl

theorem teethMap_child (i : Bool) (s : List ℕ) (k : ℕ) :
    teethMap i (s ++ [k]) = teethMap i s ++ [i] ++ List.replicate k false ++ [true] := by
  simp [teethMap,List.append_assoc]

theorem teethMap_prefix (i : Bool) {s t : List ℕ} (h : s <+: t) :
    teethMap i s <+: teethMap i t := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨teethMap i r,(List.flatMap_append).symm⟩

/-- The first one after a direction bit determines the entire block. -/
theorem teethMap_block_unique {k l : ℕ} {a b : BinNode}
    (h : List.replicate k false ++ true :: a = List.replicate l false ++ true :: b) :
    k = l ∧ a = b := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => exact ⟨rfl,(List.cons.inj h).2⟩
    | succ l => simp [List.replicate_succ] at h
  | succ k ih =>
    cases l with
    | zero => simp [List.replicate_succ] at h
    | succ l =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
      obtain ⟨he,hab⟩ := ih h
      exact ⟨congrArg Nat.succ he,hab⟩

theorem teethMap_injective (i : Bool) : Injective (teethMap i) := by
  intro s
  induction s with
  | nil =>
    intro t h
    cases t with
    | nil => rfl
    | cons l t => simp [teethMap] at h
  | cons k s ih =>
    intro t h
    cases t with
    | nil => simp [teethMap] at h
    | cons l t =>
      simp only [teethMap,List.flatMap_cons,List.cons_append,List.append_assoc,
        List.nil_append,List.cons.injEq,true_and] at h
      obtain ⟨he,ht⟩ := teethMap_block_unique h
      exact congrArg₂ List.cons he (ih ht)

theorem teethMap_branch (i : Bool) (x : BaireCode) :
    IsBinaryChain i (teethMap i ∘ stem x) := by
  intro n
  simp only [comp_apply,stem,List.ofFn_succ',List.concat_eq_append,Fin.val_castSucc,
    Fin.val_last,teethMap_child]
  exact ⟨List.replicate (x n) false ++ [true],by simp only [List.append_assoc]⟩

#print axioms teethMap_nil
#print axioms teethMap_child
#print axioms teethMap_prefix
#print axioms teethMap_block_unique
#print axioms teethMap_injective
#print axioms teethMap_branch

end InvariantsUniversality.Return.CountableSeparation
