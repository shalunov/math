import IU1853BinaryTypes

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation

/-- At a fixed sequence of strictly increasing levels, the two directions
at every child determine an injection preserving directions on all extensions. -/
theorem strong_from_children {φ : BinNode → BinNode} {l : ℕ → ℕ}
    (hstrict : StrictMono l) (hlen : ∀ x, (φ x).length = l x.length)
    (hchild : ∀ x b, φ x ++ [b] <+: φ (x ++ [b])) :
    Injective φ ∧ PreservesDirections φ := by
  constructor
  · intro x
    induction x using List.reverseRec with
    | nil =>
      intro y h
      have e := congrArg List.length h
      rw [hlen,hlen] at e
      exact (List.eq_nil_of_length_eq_zero (hstrict.injective e.symm)).symm
    | append_singleton x b ih =>
      intro y h
      have e := congrArg List.length h
      rw [hlen,hlen] at e
      have he := hstrict.injective e
      rcases List.eq_nil_or_concat' y with rfl | ⟨z,c,rfl⟩
      · simp at he
      simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at he
      have hbits : φ x ++ [b] = φ z ++ [c] := by
        have hleft := List.prefix_iff_eq_take.1 (hchild x b)
        have hright := List.prefix_iff_eq_take.1 (hchild z c)
        rw [h,List.length_append,hlen,he] at hleft
        rw [List.length_append,hlen] at hright
        exact hleft.trans hright.symm
      obtain ⟨hx,hb⟩ := List.append_singleton_inj.1 hbits
      rw [ih hx,hb]
  · intro x y b h
    obtain ⟨r,rfl⟩ := h
    induction r using List.reverseRec with
    | nil => simpa only [List.append_nil] using hchild x b
    | append_singleton r c ih =>
      rw [← List.append_assoc]
      exact ih.trans ((List.prefix_append _ [c]).trans (hchild _ c))

/-- Complete the prescribed zero spine and its right-hand teeth to a
strong binary subtree. At other vertices pad the chosen digit by zeros
up to the next prescribed level. -/
theorem strong_comb_extension (S T : ℕ → BinNode) (hs : IsBinaryChain false S)
    (ht : ∀ n, S n ++ [true] <+: T n)
    (hl : ∀ n, (T n).length = (S (n+1)).length) :
    ∃ φ : BinNode → BinNode, Injective φ ∧ PreservesDirections φ ∧
      (∀ x, (φ x).length = (S x.length).length) ∧
      ∀ n, φ (List.replicate n false ++ [true]) = T n := by
  let l (n : ℕ) := (S n).length
  have hstrict : StrictMono l := by
    apply strictMono_nat_of_lt_succ
    intro n
    change l n + 1 ≤ l (n+1)
    simpa only [List.length_append,List.length_singleton,l] using (hs n).length_le
  let step (x : BinNode) (b : Bool) (y : BinNode) : BinNode :=
    if x = List.replicate x.length false then
      if b then T x.length else S (x.length+1)
    else y ++ [b] ++ List.replicate (l (x.length+1) - (l x.length + 1)) false
  let φ : BinNode → BinNode := List.reverseRec (motive := fun _ => BinNode) (S 0) step
  have hnil : φ [] = S 0 := List.reverseRec_nil _ _
  have hstep (x : BinNode) (b : Bool) : φ (x ++ [b]) = step x b (φ x) :=
    List.reverseRec_concat b x _ _
  have hspine (n : ℕ) : φ (List.replicate n false) = S n := by
    cases n with
    | zero => exact hnil
    | succ n => simp [List.replicate_succ',hstep,step]
  have hlen (x : BinNode) : (φ x).length = l x.length := by
    induction x using List.reverseRec with
    | nil => rw [hnil]; rfl
    | append_singleton x b ih =>
      rw [hstep,List.length_append,List.length_singleton]
      unfold step
      split
      · cases b
        · rfl
        · exact hl _
      · simp only [List.length_append,List.length_replicate,List.length_singleton,ih]
        exact Nat.add_sub_of_le (hstrict (Nat.lt_succ_self _))
  have hchild (x : BinNode) (b : Bool) : φ x ++ [b] <+: φ (x ++ [b]) := by
    rw [hstep]
    unfold step
    split
    · next h =>
        have hval : φ x = S x.length := (congrArg φ h).trans (hspine _)
        rw [hval]
        cases b
        · exact hs _
        · exact ht _
    · exact List.prefix_append _ _
  obtain ⟨hinj,hdir⟩ := strong_from_children hstrict hlen hchild
  refine ⟨φ,hinj,hdir,hlen,?_⟩
  intro n
  simp [hstep,step]

#print axioms strong_from_children
#print axioms strong_comb_extension

end InvariantsUniversality.Return.CountableSeparation
