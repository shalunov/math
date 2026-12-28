module

public import Local

/-!
Choose all widths in advance. At every coordinate the slowest scale
dominates the final scales of *earlier* coordinates. The number of
stages depends only on the number of ambient coordinates.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set
open scoped Pointwise

variable {d p k n s j l a : ℕ} {i r : Fin d}

def plan (p n s j : ℕ) : Width d :=
  fun i => s^(n^(i.val*(2*p+1)+j))

def cap (d p n : ℕ) := n^(d*(2*p+1)+2*p)

theorem planLow (h : 2 ≤ s) (m : 0 < n) (p j : ℕ) (i : Fin d) :
    s ≤ plan p n s j i := self_power h (pow_pos m _)

theorem planLe (h : 2 ≤ s) (m : 0 < n) (u : i ≤ r) (v : j ≤ l) :
    plan p n s j i ≤ plan p n s l r :=
  power_up h (Nat.pow_le_pow_right m
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Fin.le_def.mp u)) v))

theorem planThrough (h : 2 ≤ s) (m : 0 < n) (p j : ℕ) (i : Fin d) :
    Through (plan p n s j) i (plan p n s j i) :=
  fun _ e => planLe h m e le_rfl

theorem planHigh (h : 2 ≤ s) (m : 0 < n) (v : j ≤ 2*p) (i : Fin d) :
    plan p n s j i ≤ s^(cap d p n) :=
  power_up h (Nat.pow_le_pow_right m
    (Nat.add_le_add (Nat.mul_le_mul_right _ i.isLt.le) v))

theorem planEarlier (h : 2 ≤ s) (m : 0 < n) (p j : ℕ) (i : Fin d) :
    Past (plan p n s (2*p)) i (plan p n s j i) := by
  intro r hr
  have t := Nat.mul_le_mul_right (2*p+1) (Nat.succ_le_of_lt (Fin.lt_def.mp hr))
  rw [Nat.succ_mul] at t
  exact power_up h (Nat.pow_le_pow_right m (by omega))

theorem planNext (h : 2 ≤ s) (m : 0 < n) (u : k ≤ n) (v : j < l) :
    scale (plan p n s j : Width d) k ≤ plan p n s l := by
  intro i
  have eq : scale (plan p n s j : Width d) n i = plan p n s (j+1) i := by
    unfold scale plan
    rw [← Nat.add_assoc,pow_succ n,pow_mul]
  exact (power_up (h.trans (planLow h m p j i)) u).trans
    (eq.le.trans (planLe h m le_rfl v))

theorem planWindow (h : 2 ≤ s) (m : 0 < n) (v : j ≤ 2*p) :
    Window s (s^(cap d p n)) (plan p n s j : Width d) (plan p n s (2*p)) :=
  ⟨h,self_power h (pow_pos m _),planLow h m p j,
    fun _ => planLe h m le_rfl v,planHigh h m le_rfl,
    planThrough h m p j,planEarlier h m p j⟩

theorem planSpaced (h : 2 ≤ s) (u : k < n) (p' : 0 < p) :
    Spaced (plan p n s (2*p) : Width d) k := by
  have m : 0 < n := by omega
  intro i
  let a := (plan p n s 0 : Width d) i
  have t := h.trans (planLow h m p 0 i)
  refine ⟨a,t,planEarlier h m p 0 i,?_⟩
  calc
    _ ≤ a*a^k := Nat.mul_le_mul_right _ t
    _ = a^(k+1) := (pow_succ' _ _).symm
    _ ≤ _ := planNext h m u (show 0 < 2*p by omega) i

end Weiss.Box
