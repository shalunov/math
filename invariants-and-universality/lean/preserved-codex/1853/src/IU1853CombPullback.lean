import IU1853BinaryTypes

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation

theorem prefix_image_of_preservesDirections {φ : BinNode → BinNode} (hd : PreservesDirections φ)
    {x y : BinNode} (h : x <+: y) : φ x <+: φ y := by
  obtain ⟨w,rfl⟩ := h
  cases w with
  | nil => rw [List.append_nil]
  | cons i w =>
    exact (List.prefix_append _ _).trans (hd _ _ i ⟨w, by simp⟩)

theorem equal_digit_of_common_extension {x y : BinNode} {i j : Bool}
    (hi : x ++ [i] <+: y) (hj : x ++ [j] <+: y) : i = j := by
  have he : x ++ [i] = x ++ [j] :=
    (List.prefix_of_prefix_length_le hi hj (by simp)).eq_of_length (by simp)
  exact (List.cons.inj (List.append_cancel_left he)).1

theorem fork_maximal_prefix {x y p q : BinNode} {i j : Bool} (hne : i ≠ j)
    (hx : p ++ [i] <+: x) (hy : p ++ [j] <+: y)
    (hq : q <+: x) (hq' : q <+: y) : q <+: p := by
  have hle : q.length ≤ p.length := by
    by_contra! h
    apply hne
    exact equal_digit_of_common_extension
      (List.prefix_of_prefix_length_le hx hq (by simpa only [List.length_append,
        List.length_singleton] using Nat.succ_le_of_lt h))
      (List.prefix_of_prefix_length_le hy hq' (by simpa only [List.length_append,
        List.length_singleton] using Nat.succ_le_of_lt h))
  exact List.prefix_of_prefix_length_le hq ((List.prefix_append _ _).trans hx) hle

theorem fork_of_incomparable {x y : BinNode} (hx : ¬ x <+: y) (hy : ¬ y <+: x) :
    ∃ q : BinNode, ∃ i j : Bool, i ≠ j ∧ q ++ [i] <+: x ∧ q ++ [j] <+: y := by
  induction x generalizing y with
  | nil => exact (hx List.nil_prefix).elim
  | cons i x ih =>
    cases y with
    | nil => exact (hy List.nil_prefix).elim
    | cons j y =>
      by_cases h : i = j
      · subst j
        obtain ⟨q,a,b,hn,ha,hb⟩ :=
          ih (y := y) (fun h => hx ((List.prefix_cons_inj i).2 h))
            (fun h => hy ((List.prefix_cons_inj i).2 h))
        exact ⟨i :: q,a,b,hn,(List.prefix_cons_inj i).2 ha,(List.prefix_cons_inj i).2 hb⟩
      · exact ⟨[],i,j,h,(List.prefix_cons_inj i).2 List.nil_prefix,
          (List.prefix_cons_inj j).2 List.nil_prefix⟩

/-- The meeting node of two image teeth is itself an image node.
There is no extra assumption on the spine of the image comb. -/
theorem fork_pullback {φ : BinNode → BinNode} (hd : PreservesDirections φ)
    {x y p : BinNode} (hx : p ++ [false] <+: φ x) (hy : p ++ [true] <+: φ y) :
    ∃ q : BinNode, φ q = p ∧ q ++ [false] <+: x ∧ q ++ [true] <+: y := by
  have hxy : ¬ x <+: y := by
    intro h
    exact Bool.false_ne_true (equal_digit_of_common_extension
      (hx.trans (prefix_image_of_preservesDirections hd h)) hy)
  have hyx : ¬ y <+: x := by
    intro h
    exact Bool.false_ne_true (equal_digit_of_common_extension hx
      (hy.trans (prefix_image_of_preservesDirections hd h)))
  obtain ⟨q,i,j,hne,hi,hj⟩ := fork_of_incomparable hxy hyx
  have hi' := hd _ _ _ hi
  have hj' := hd _ _ _ hj
  have h₁ := fork_maximal_prefix Bool.false_ne_true hx hy
    ((List.prefix_append _ _).trans hi') ((List.prefix_append _ _).trans hj')
  have h₂ := fork_maximal_prefix hne hi' hj'
    ((List.prefix_append _ _).trans hx) ((List.prefix_append _ _).trans hy)
  have he := h₁.eq_of_length_le h₂.length_le
  rw [he] at hi' hj'
  rw [equal_digit_of_common_extension hi' hx] at hi
  rw [equal_digit_of_common_extension hj' hy] at hj
  exact ⟨q,he,hi,hj⟩

/-- For a strong subtree, pull back every (0,1)-comb of teeth.
Consecutive pairs recover the spine, and reflected level order gives
the strict inequalities between tooth and following spine. -/
theorem strong_comb_pullback {φ : BinNode → BinNode} (hd : PreservesDirections φ)
    (hl : ∀ x y, (φ x).length < (φ y).length → x.length < y.length)
    {t : ℕ → BinNode} (ht : IsZeroOneComb (φ ∘ t)) : IsZeroOneComb t := by
  obtain ⟨s,hs,hts⟩ := ht
  have hp (n : ℕ) : ∃ q : BinNode, φ q = s n ∧ q ++ [false] <+: t (n+1) ∧
      q ++ [true] <+: t n :=
    fork_pullback hd ((hs n).trans ((List.prefix_append _ _).trans (hts (n+1)).1))
      (hts n).1
  choose q hq hz ho using hp
  have hlen (n : ℕ) : (t n).length < (q (n+1)).length := by
    apply hl
    rw [hq]
    exact (hts n).2
  refine ⟨q,?_,fun n => ⟨ho n,hlen n⟩⟩
  intro n
  apply List.prefix_of_prefix_length_le (hz n) ((List.prefix_append _ _).trans (ho (n+1)))
  have h : (q n ++ [true]).length ≤ (t n).length := (ho n).length_le
  simpa only [List.length_append,List.length_singleton] using h.trans (hlen n).le

#print axioms fork_pullback
#print axioms strong_comb_pullback

end InvariantsUniversality.Return.CountableSeparation
