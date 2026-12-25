import IU1853StrongApproximation
import IU1853StrongTreeReader

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- Every later tree in the sequence keeps all the levels already fixed. -/
theorem fusion_refines_of_le {T : ℕ → Tree} (h : ∀ n, Refines n (T (n+1)) (T n))
    {n m : ℕ} (hm : n ≤ m) : Refines n (T m) (T n) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨subset_rfl,fun _ _ => rfl⟩
  | succ m hm ih => exact ((h m).mono hm).trans ih

/-- The diagonal takes the entire k-th binary level from the first tree
where it has been fixed. Adjacent levels are read together in one tree. -/
theorem strong_fusion (T : ℕ → Tree) (h : ∀ n, Refines n (T (n+1)) (T n)) :
    ∃ U : Tree, ∀ n, Refines n U (T n) := by
  let φ (x : BinNode) := (T (x.length+1)).val x
  have fixed (x : BinNode) {m : ℕ} (hx : x.length < m) : φ x = (T m).val x :=
    ((fusion_refines_of_le h (show x.length+1 ≤ m from hx)).2 x (Nat.lt_succ_self _)).symm
  let l (n : ℕ) := height (T (n+1)) n
  have hlen (x : BinNode) : (φ x).length = l x.length := height_eq _ _
  have hs : StrictMono l := by
    apply strictMono_nat_of_lt_succ
    intro n
    have e : height (T (n+2)) n = l n :=
      congrArg List.length ((h (n+1)).2 (List.replicate n false) (by simp))
    exact e ▸ (height_strict (T (n+2)) (Nat.lt_succ_self n))
  have hchild (x : BinNode) (b : Bool) : φ x ++ [b] <+: φ (x ++ [b]) := by
    rw [fixed x (m := x.length+2) (by omega), fixed (x ++ [b]) (m := x.length+2) (by simp)]
    exact (T (x.length+2)).property.2.1 x (x ++ [b]) b List.prefix_rfl
  obtain ⟨hi,hd⟩ := strong_from_children hs hlen hchild
  let U : Tree := ⟨φ,hi,hd,l,hs,hlen⟩
  refine ⟨U,fun n => ⟨?_,fun x hx => fixed x hx⟩⟩
  rintro _ ⟨x,rfl⟩
  let m := max n (x.length+1)
  exact (fusion_refines_of_le h (show n ≤ m from le_max_left _ _)).1
    ⟨x,(fixed x (m := m) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))).symm⟩

/-- An ambient node shorter than n cannot come from an address at level n
or higher, so membership is determined by the first n domain levels. -/
theorem Agree.range_iff {n : ℕ} {S T : Tree} (h : Agree n S T) {x : BinNode}
    (hx : x.length < n) : x ∈ range S.val ↔ x ∈ range T.val := by
  have forward {U V : Tree} (a : Agree n U V) (hu : x ∈ range U.val) : x ∈ range V.val := by
    obtain ⟨y,rfl⟩ := hu
    rw [height_eq] at hx
    exact ⟨y,(a y ((height_ge U y.length).trans_lt hx)).symm⟩
  exact ⟨forward h,forward h.symm⟩

theorem Agree.bits_eq {n : ℕ} {S T : Tree} (h : Agree n S T) (x : BinNode)
    (hx : x.length < n) : strongTreeBits S.val x = strongTreeBits T.val x := by
  apply Bool.eq_iff_iff.2
  rw [strongTreeBits_true_iff,strongTreeBits_true_iff]
  exact h.range_iff hx

theorem fusion_range_eq {T : ℕ → Tree} {U : Tree} (h : ∀ n, Refines n U (T n)) :
    range U.val = ⋂ n, range (T n).val := by
  exact Set.Subset.antisymm (subset_iInter fun n => (h n).1)
    (fun x hx => ((h (x.length+1)).2.range_iff (Nat.lt_succ_self x.length)).2
      (mem_iInter.1 hx _))

#print axioms fusion_refines_of_le
#print axioms strong_fusion
#print axioms Agree.range_iff
#print axioms Agree.bits_eq
#print axioms fusion_range_eq

end InvariantsUniversality.Return.CountableSeparation.Milliken
