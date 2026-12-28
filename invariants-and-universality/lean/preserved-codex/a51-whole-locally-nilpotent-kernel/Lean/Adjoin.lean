module

public import Scheme

/-!
Adjoin one generator on the left of a triangular family. Multiplication
moves the second leading power past the first tail using the iterated
conjugation map. Conjugation by any ambient generator remains triangular
when the commutator belongs to the old image.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set

variable {d e : ℕ} {G X : Type*} [Group G] {a b : G} {V : Vars X}
  {x y : Vec d} {z w : X → Vec d} {i j : Fin d}

def attach (a : ℤ) (v : Vec d) : Vec (d+1) := Fin.cons a v
def drop (v : Vec (d+1)) : Vec d := fun j => v j.succ

@[simp] theorem attach_head (a : ℤ) (v : Vec d) : attach a v 0 = a := rfl
@[simp] theorem attach_tail (a : ℤ) (v : Vec d) (j : Fin d) : attach a v j.succ = v j :=
  Fin.cons_succ _ _ _
@[simp] theorem drop_attach (a : ℤ) (v : Vec d) : drop (attach a v) = v :=
  funext fun _ => attach_tail _ _ _
@[simp] theorem drop_zero : drop (0 : Vec (d+1)) = 0 := rfl
@[simp] theorem attach_drop (v : Vec (d+1)) : attach (v 0) (drop v) = v :=
  Fin.cons_self_tail v
@[simp] theorem attach_zero : attach 0 (0 : Vec d) = 0 :=
  attach_drop 0

theorem head_lt (i : Fin d) : (0 : Fin (d+1)) < i.succ := Nat.zero_lt_succ _

namespace Scheme
variable (m : Scheme G d)

/-- Algebraic composition without assuming associativity on vectors. -/
theorem adjoin (p : m.Conjugates a) :
    ∃ n : Scheme G (d+1), ∀ x, n.eval x = a^(x 0) * m.eval (drop x) := by
  obtain ⟨f,u,v⟩ := p
  obtain ⟨w,unit,law,base,step⟩ := u.iterate
  have val (k : ℤ) (x : Vec d) : m.eval (w k x) = conjBy (m.eval x) (a^k) := by
    have recu (k : ℤ) (x : Vec d) :
        m.eval (w (k+1) x) = conjBy (m.eval (w k x)) a := by rw [step,v]
    induction k using Int.induction_on with
    | zero => rw [base,zpow_zero]; simp [conjBy]
    | succ k ih => rw [recu,ih,zpow_add,zpow_one,conjBy_word]
    | pred k ih =>
      have z := recu (-(k:ℤ)-1) x
      rw [sub_add_cancel,ih] at z
      rw [zpow_sub,zpow_one,conjBy_word,z]
      unfold conjBy
      group
  let ev (x : Vec (d+1)) := a^(x 0) * m.eval (drop x)
  let mul (x y : Vec (d+1)) :=
    attach (x 0+y 0) (m.mult (w (y 0) (drop x)) (drop y))
  refine ⟨⟨ev,by simp [ev,m.unit],mul,?_,?_,?_,?_⟩,fun _ => rfl⟩
  · intro x
    simp [mul,unit,m.left]
  · intro x
    simp [mul,base,m.right]
  · intro x y
    simp only [ev,mul,attach_head,drop_attach,m.product,val,zpow_add,conjBy]
    group
  intro i
  cases i using Fin.cases with
  | zero => exact (Integral.const 0).congr fun _ => by simp [mul]
  | succ i =>
    let V := paired i.succ
    let A (v : Vec (d+1) × Vec (d+1)) := w (v.2 0) (drop v.1)
    have dif (j : Fin d) (p : j ≤ i) : Integral V (fun v => A v j - v.1 j.succ) :=
      (law j).onTime (V := V) (n := fun v => v.2 0) (z := fun v => drop v.1)
        (Integral.pairRight (head_lt i))
        (fun l h => Integral.pairLeft (Fin.succ_lt_succ_iff.mpr (h.trans_le p)))
    have first (j : Fin d) (p : j < i) : Integral V (fun v => A v j) :=
      ((dif _ p.le).add (Integral.pairLeft (Fin.succ_lt_succ_iff.mpr p))).congr
        fun _ => sub_add_cancel _ _
    have l := (m.law i).onPair (z := A) (u := fun v => drop v.2) first
      (fun _ e => Integral.pairRight (Fin.succ_lt_succ_iff.mpr e))
    refine (l.add (dif _ le_rfl)).congr fun v => ?_
    simp only [mul,A,attach_tail,drop]
    ring

theorem zeroLead (x : Vec (d+1)) : Before 0 x 0 :=
  fun _ l => (not_lt_of_ge (Fin.zero_le _) l).elim

theorem change {n : Scheme G (d+1)} (ev : ∀ x, n.eval x = a^(x 0) * m.eval (drop x))
    (p : m.Conjugates b) (h : corr a b ∈ m.image) : n.Conjugates b := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨f,u,w⟩ := p
  let A := attach 1 v
  let L (x : Vec (d+1)) := n.power (x 0) A
  let R (x : Vec (d+1)) := attach 0 (f (drop x))
  let F (x : Vec (d+1)) := n.mult (L x) (R x)
  have lead (x) : L x 0 = x 0 := by
    unfold L
    rw [n.powLead (zeroLead _)]
    simp [A]
  have re (x) : R x 0 = 0 := rfl
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · simp [F,L,R,n.powZero,u.1,n.left]
  · intro i
    cases i using Fin.cases with
    | zero =>
      exact (Integral.const 0).congr fun x => by unfold F; rw [
        n.lead (zeroLead (R x)),lead,re,add_zero,sub_self]
    | succ i =>
      have l : Regular (lower i.succ) L :=
        n.powReg (Integral.coord (head_lt i)) (fun _ => .const _)
      have changeTail (j : Fin d) (e : j ≤ i) :
          Integral (lower i.succ) (fun x => R x j.succ - x j.succ) := by
        simp only [R,attach_tail]
        exact (u.2 j).onLower (z := drop) (fun _ s =>
          Integral.coord (Fin.succ_lt_succ_iff.mpr (s.trans_le e)))
      have r (j : Fin (d+1)) (e : j < i.succ) : Integral (lower i.succ) (fun x => R x j) := by
        cases j using Fin.cases with
        | zero => exact .const 0
        | succ j => exact ((changeTail j (Fin.succ_lt_succ_iff.mp e).le).add
            (Integral.coord e)).congr fun _ => sub_add_cancel _ _
      have t := (n.law i.succ).onPair (z := L) (u := R) (fun _ _ => l _) r
      refine ((t.add (l i.succ)).add (changeTail i le_rfl)).congr fun _ => ?_
      simp only [F]
      ring
  intro x
  have e : n.eval A = conjBy a b := by
    simp only [ev,A,attach_head,drop_attach,hv,zpow_one,conj_corr]
  change n.eval (n.mult _ _) = _
  rw [n.product,show L x = n.power (x 0) A from rfl,n.powers,e]
  have a' : n.eval (R x) = conjBy (m.eval (drop x)) b := by
    simp [ev,R,w]
  rw [a',ev,conjBy_mul]
  apply congrArg (fun z => z * conjBy _ b)
  simpa only [conjBy,MulAut.conj_apply,inv_inv] using (map_zpow (MulAut.conj b⁻¹) a (x 0)).symm

end Scheme
end Weiss.Box
