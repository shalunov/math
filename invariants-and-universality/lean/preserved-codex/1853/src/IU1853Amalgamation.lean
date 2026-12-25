import IU1853StrongFactor
import IU1853SynchronizedGraft
import Mathlib.Data.List.Infix

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- Number of levels of the larger tree needed to contain the
first n levels of the subtree in its own coordinates. -/
def depth (R : Tree) : ℕ → ℕ
  | 0 => 0
  | n+1 => height R n + 1

theorem depth_le_height (R : Tree) (n : ℕ) : depth R n ≤ height R n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact height_strict R (Nat.lt_succ_self n)

variable {n : ℕ}

/-- The part of the selected tree above a specified address, with
the common initial depth removed. This does not skip further levels. -/
def coneTailMap (R : Tree) (i : Front n) (x : BinNode) : BinNode :=
  (R.val (i.val ++ x)).drop (depth R n)

theorem coneTail_length (R : Tree) (i : Front n) (x : BinNode) :
    (coneTailMap R i x).length = height R (n + x.length) - depth R n := by
  rw [coneTailMap,List.length_drop,height_eq,List.length_append,i.property]

theorem coneTail_strong (R : Tree) (i : Front n) : StrongBinary (coneTailMap R i) := by
  let l (k : ℕ) := height R (n+k) - depth R n
  have hge (k : ℕ) : depth R n ≤ height R (n+k) :=
    (depth_le_height R n).trans ((height_strict R).monotone (Nat.le_add_right n k))
  have hstrict : StrictMono l := by
    intro k m hkm
    have ha := hge k
    have hb := height_strict R (Nat.add_lt_add_left hkm n)
    unfold l
    omega
  have hc (x : BinNode) (b : Bool) :
      coneTailMap R i x ++ [b] <+: coneTailMap R i (x ++ [b]) := by
    have hle : depth R n ≤ (R.val (i.val ++ x)).length := by
      rw [height_eq,List.length_append,i.property]
      exact hge _
    have h := R.property.2.1 (i.val ++ x) ((i.val ++ x) ++ [b]) b List.prefix_rfl
    have hd := h.drop (depth R n)
    rw [List.drop_append_of_le_length hle,List.append_assoc] at hd
    exact hd
  obtain ⟨hi,hp⟩ := strong_from_children hstrict (coneTail_length R i) hc
  exact ⟨hi,hp,l,hstrict,coneTail_length R i⟩

def coneTail (R : Tree) (i : Front n) : Tree := ⟨coneTailMap R i,coneTail_strong R i⟩

theorem coneTail_height (R : Tree) (i : Front n) (k : ℕ) :
    height (coneTail R i) k = height R (n+k) - depth R n := by
  change (coneTailMap R i (List.replicate k false)).length = _
  rw [coneTail_length,List.length_replicate]

/-- At a cone used by the prescribed front choose the corresponding
address. Elsewhere any address supplies the same levels. -/
noncomputable def assignedFront (R : Tree) (n : ℕ) (q : Front (depth R n)) : Front n := by
  classical
  exact if h : ∃ i : Front n, q.val <+: R.val i.val then h.choose else frontBase n

noncomputable def assignedTail (R : Tree) (n : ℕ) (q : Front (depth R n)) : Tree :=
  coneTail R (assignedFront R n q)

theorem assignedTail_sync (R : Tree) (n : ℕ) : Synchronized (assignedTail R n) := by
  intro i j k
  rw [assignedTail,assignedTail,coneTail_height,coneTail_height]

theorem assignedTail_active (R : Tree) (n : ℕ) (q : Front (depth R n))
    (h : ∃ i : Front n, q.val <+: R.val i.val) (x : BinNode) :
    q.val ++ (assignedTail R n q).val x ∈ range R.val := by
  classical
  let i := assignedFront R n q
  have hi : q.val <+: R.val i.val := by
    unfold i assignedFront
    rw [dite_eq_left h]
    exact h.choose_spec
  have hp : q.val <+: R.val (i.val ++ x) :=
    hi.trans (prefix_image_of_preservesDirections R.property.2.1 (List.prefix_append _ _))
  refine ⟨i.val ++ x,?_⟩
  change R.val (i.val ++ x) = q.val ++ (R.val (i.val ++ x)).drop (depth R n)
  have he := (List.prefix_iff_eq_append.1 hp).symm
  rwa [q.property] at he

/-- For a subtree agreeing at the first n+1 levels, the boundary
digit of any deeper node puts its address in an active graft cone. -/
theorem graft_active_cone (T R Q : Tree) (n : ℕ)
    (ha : Agree (n+1) (compose (graft T (assignedTail_sync R (n+1))) Q) (compose T R))
    (x : BinNode) (hx : n < x.length) :
    ∃ q : Front (depth R (n+1)), q.val <+: Q.val x ∧
      ∃ i : Front (n+1), q.val <+: R.val i.val := by
  let p := x.take n
  let b := x[n]
  have hp : p.length = n := (List.length_take ..).trans (min_eq_left hx.le)
  have hpx : p ++ [b] <+: x := by
    have h := List.take_prefix (n+1) x
    rw [List.take_succ_eq_append_getElem hx] at h
    exact h
  have hlen : (R.val p).length = height R n := by rw [height_eq,hp]
  have hsmall : (R.val p).length < depth R (n+1) := by rw [hlen,depth]; exact Nat.lt_succ_self _
  have hstem : Q.val p = R.val p := by
    have he := ha p (by rw [hp]; exact Nat.lt_succ_self _)
    change T.val (graftMap (assignedTail R (n+1)) (Q.val p)) = T.val (R.val p) at he
    apply (graftMap_strong (assignedTail_sync R (n+1))).1
    rw [graftMap_stem _ _ hsmall]
    exact T.property.1 he
  let q : Front (depth R (n+1)) :=
    ⟨R.val p ++ [b],by rw [List.length_append,List.length_singleton,hlen,depth]⟩
  refine ⟨q,?_,⟨p ++ [b],by rw [List.length_append,List.length_singleton,hp]⟩,?_⟩
  · have h := Q.property.2.1 p x b hpx
    rwa [hstem] at h
  · exact R.property.2.1 p (p ++ [b]) b List.prefix_rfl

/-- A.3(b) in the original strong subtree order. The common depth
is fixed, with no restriction on the subtree beyond agreement at
the specified approximation. -/
theorem amalgamate (T R : Tree) (n : ℕ) :
    ∃ W : Tree, Refines (depth R n) W T ∧
      ∀ U : Tree, Subtree U W → Agree n U (compose T R) → Subtree U (compose T R) := by
  cases n with
  | zero =>
    refine ⟨compose T R,⟨compose_subtree _ _,?_⟩,fun _ h _ => h⟩
    intro x hx
    exact (Nat.not_lt_zero x.length hx).elim
  | succ n =>
    let hs := assignedTail_sync R (n+1)
    let W := graft T hs
    refine ⟨W,graft_refines T hs,?_⟩
    intro U hu ha
    obtain ⟨Q,rfl⟩ := factor_subtree hu
    rintro _ ⟨x,rfl⟩
    by_cases hx : x.length < n+1
    · exact ⟨x,(ha x hx).symm⟩
    obtain ⟨q,⟨z,hz⟩,hq⟩ := graft_active_cone T R Q n ha x (Nat.le_of_not_gt hx)
    obtain ⟨y,hy⟩ := assignedTail_active R (n+1) q hq z
    refine ⟨y,?_⟩
    change T.val (R.val y) = (graft T hs).val (Q.val x)
    rw [← hz,graft_cone,hy]

#print axioms coneTail_strong
#print axioms assignedTail_sync
#print axioms assignedTail_active
#print axioms graft_active_cone
#print axioms amalgamate

end InvariantsUniversality.Return.CountableSeparation.Milliken
