module
public import IU156Truncated
public import Mathlib.Data.Nat.Choose.Dvd

/-! Corollary 15.6.3. The translation of the nth power is the geometric sum
of the action applied to the original translation. Expanding in D = u−1,
only the terms 1,D,D² survive. -/
@[expose] public section
open Multiplicative
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Truncated
noncomputable section

variable {T U : Type u} [AddCommGroup T] [AddCommGroup U]
variable (f : Multiplicative U →* MulAut (Multiplicative T))

def delta (v : U) : T →+ T := AddMonoidHom.mk'
  (fun x => (f (ofAdd v) (ofAdd x)).toAdd - x)
  (by intro x y; simp; abel)

theorem power_right (x : Split.Seed f) (n : ℕ) :
    (x ^ n).right.toAdd = n • x.right.toAdd := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,SemidirectProduct.mul_right,toAdd_mul,ih,add_smul,one_smul]

theorem power_left (h3 : ∀ (v : U) (m : T),
    delta f v (delta f v (delta f v m)) = 0) (x : Split.Seed f) (n : ℕ) :
    (x ^ n).left.toAdd = n • x.left.toAdd +
      n.choose 2 • delta f x.right.toAdd x.left.toAdd +
      n.choose 3 • delta f x.right.toAdd (delta f x.right.toAdd x.left.toAdd) := by
  have h (y : Multiplicative T) :
      (f x.right y).toAdd = y.toAdd + delta f x.right.toAdd y.toAdd := by
    change (f x.right y).toAdd = y.toAdd + ((f x.right y).toAdd - y.toAdd)
    abel
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',SemidirectProduct.mul_left,toAdd_mul,h,ih,map_add,map_add,
      map_nsmul,map_nsmul,map_nsmul,h3,smul_zero,Nat.choose_succ_succ,
      Nat.choose_succ_succ,Nat.choose_one_right,add_smul,add_smul,add_smul,one_smul]
    abel

theorem nil_delta (K : Type) [Field K] [NeZero (2 : K)] (v : V.{u} K) (m : M.{u} K) :
    delta (φ K) v (delta (φ K) v (delta (φ K) v m)) = 0 := diff_triple v v v m

#print axioms power_right
#print axioms power_left
#print axioms nil_delta
end
end IU.Root.Ch17.JointGroups.Boundary.Truncated
