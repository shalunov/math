import IU1853StrongFiniteFront

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

variable {n : ℕ}

/-- All open cones on the next frontier receive strong subtrees
with exactly the same sequence of levels. -/
def Synchronized (D : Front n → Tree) : Prop :=
  ∀ i j k, height (D i) k = height (D j) k

def frontBase (n : ℕ) : Front n := ⟨List.replicate n false,List.length_replicate ..⟩

theorem decompose_front (x : BinNode) (h : n ≤ x.length) :
    ∃ i : Front n, ∃ y : BinNode, x = i.val ++ y :=
  ⟨⟨x.take n,(List.length_take ..).trans (min_eq_left h)⟩,x.drop n,(List.take_append_drop ..).symm⟩

def graftMap (D : Front n → Tree) (x : BinNode) : BinNode :=
  if h : n ≤ x.length then
    x.take n ++ (D ⟨x.take n,(List.length_take ..).trans (min_eq_left h)⟩).val (x.drop n)
  else x

theorem graftMap_stem (D : Front n → Tree) (x : BinNode) (hx : x.length < n) :
    graftMap D x = x := by
  unfold graftMap
  exact dite_eq_right (Nat.not_le_of_gt hx)

theorem graftMap_cone (D : Front n → Tree) (i : Front n) (y : BinNode) :
    graftMap D (i.val ++ y) = i.val ++ (D i).val y := by
  have h : n ≤ (i.val ++ y).length := by rw [List.length_append,i.property]; omega
  unfold graftMap
  rw [dite_eq_left h]
  have hi : (⟨(i.val ++ y).take n,(List.length_take ..).trans (min_eq_left h)⟩ : Front n) = i :=
    Subtype.ext (List.take_left' i.property)
  rw [hi,List.take_left' i.property,List.drop_left' i.property]

theorem graftMap_child (D : Front n → Tree) (x : BinNode) (b : Bool) :
    graftMap D x ++ [b] <+: graftMap D (x ++ [b]) := by
  by_cases h : n ≤ x.length
  · obtain ⟨i,y,rfl⟩ := decompose_front x h
    rw [graftMap_cone,List.append_assoc,List.append_assoc,graftMap_cone]
    obtain ⟨w,hw⟩ := (D i).property.2.1 y (y ++ [b]) b List.prefix_rfl
    exact ⟨w, by rw [List.append_assoc,hw]⟩
  · rw [graftMap_stem D _ (Nat.lt_of_not_le h)]
    by_cases he : (x ++ [b]).length < n
    · rw [graftMap_stem D _ he]
    · have hi : (x ++ [b]).length = n := by
        simp only [List.length_append,List.length_singleton] at he ⊢
        omega
      let i : Front n := ⟨x ++ [b],hi⟩
      have hf := graftMap_cone D i []
      rw [List.append_nil] at hf
      change i.val <+: graftMap D i.val
      rw [hf]
      exact List.prefix_append _ _

theorem graftMap_strong {D : Front n → Tree} (hd : Synchronized D) :
    StrongBinary (graftMap D) := by
  let l (k : ℕ) := if k < n then k else n + height (D (frontBase n)) (k - n)
  have he (x : BinNode) : (graftMap D x).length = l x.length := by
    by_cases h : x.length < n
    · rw [graftMap_stem D _ h]
      exact (ite_eq_left h).symm
    obtain ⟨i,y,rfl⟩ := decompose_front x (Nat.le_of_not_gt h)
    unfold l
    rw [ite_eq_right h,graftMap_cone,List.length_append,List.length_append,i.property,
      Nat.add_sub_cancel_left,height_eq,hd i (frontBase n)]
  have hl : StrictMono l := by
    apply strictMono_nat_of_lt_succ
    intro k
    have h := (graftMap_child D (List.replicate k false) true).length_le
    simp only [List.length_append,List.length_singleton,he,List.length_replicate] at h
    exact h
  obtain ⟨hi,hp⟩ := strong_from_children hl he (graftMap_child D)
  exact ⟨hi,hp,l,hl,he⟩

def graft (T : Tree) {D : Front n → Tree} (hd : Synchronized D) : Tree :=
  compose T ⟨graftMap D,graftMap_strong hd⟩

theorem graft_refines (T : Tree) {D : Front n → Tree} (hd : Synchronized D) :
    Refines n (graft T hd) T :=
  ⟨compose_subtree _ _,fun x hx => congrArg T.val (graftMap_stem D x hx)⟩

theorem graft_cone (T : Tree) {D : Front n → Tree} (hd : Synchronized D)
    (i : Front n) (x : BinNode) :
    (graft T hd).val (i.val ++ x) = T.val (i.val ++ (D i).val x) :=
  congrArg T.val (graftMap_cone D i x)

#print axioms graftMap_strong
#print axioms graft_refines
#print axioms graft_cone

end InvariantsUniversality.Return.CountableSeparation.Milliken
