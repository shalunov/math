module
public import IU156SplitCore
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Corollary 15.6.3. Coordinates in k[t]/(t³) use the basis 1,t,t².
The complement a acts by (1+t)^a. -/
@[expose] public section
open scoped Cardinal commutatorElement
open Multiplicative SemidirectProduct
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Truncated
noncomputable section
abbrev V (K : Type) := ULift.{u} K
abbrev M (K : Type) := ULift.{u} (K × K × K)

variable {K : Type} [Field K]
def shift (a : V.{u} K) (x : M.{u} K) : M.{u} K :=
  ⟨x.down.1,x.down.2.1+a.down*x.down.1,
    x.down.2.2+a.down*x.down.2.1+a.down*(a.down-1)/2*x.down.1⟩

theorem shift_zero (x : M.{u} K) : shift 0 x = x := by
  apply ULift.ext
  simp [shift]

theorem shift_add (a : V.{u} K) (x y : M.{u} K) : shift a (x+y) = shift a x + shift a y := by
  apply ULift.ext
  simp [shift]
  constructor <;> ring

variable [NeZero (2 : K)]
theorem compose (a b : V.{u} K) (x : M.{u} K) : shift (a+b) x = shift a (shift b x) := by
  apply ULift.ext
  simp [shift]
  refine ⟨by ring,?_⟩
  have := NeZero.ne (2 : K)
  field_simp
  ring

def φ (K : Type) [Field K] [NeZero (2 : K)] :
    Multiplicative (V.{u} K) →* MulAut (Multiplicative (M.{u} K)) where
  toFun a :=
    { toFun := fun x => ofAdd (shift a.toAdd x.toAdd)
      invFun := fun x => ofAdd (shift (-a.toAdd) x.toAdd)
      left_inv := fun x => congrArg (ofAdd : M K → Multiplicative (M K)) (by
        change shift (-a.toAdd) (shift a.toAdd x.toAdd) = x.toAdd
        rw [← compose,neg_add_cancel,shift_zero])
      right_inv := fun x => congrArg (ofAdd : M K → Multiplicative (M K)) (by
        change shift a.toAdd (shift (-a.toAdd) x.toAdd) = x.toAdd
        rw [← compose,add_neg_cancel,shift_zero])
      map_mul' := fun x y => congrArg ofAdd (shift_add _ x.toAdd y.toAdd) }
  map_one' := MulEquiv.ext fun x => congrArg ofAdd (shift_zero x.toAdd)
  map_mul' a b := MulEquiv.ext fun x => congrArg ofAdd (compose a.toAdd b.toAdd x.toAdd)

abbrev Seed (K : Type) [Field K] [NeZero (2 : K)] :=
  Split.Seed (φ.{u} K)

theorem linear (K : Type) [Field K] [NeZero (2 : K)] (a : V.{u} K) (r : K) (m : M.{u} K) :
    (φ K (ofAdd a) (ofAdd (r • m))).toAdd = r • (φ K (ofAdd a) (ofAdd m)).toAdd := by
  change shift a (r • m) = r • shift a m
  apply ULift.ext
  simp [shift]
  constructor <;> ring

def tr (m : M.{u} K) : Seed.{u} K := ⟨ofAdd m,1⟩

def diff (a : V.{u} K) (m : M.{u} K) : M.{u} K := shift a m - m

theorem comm (x y : Seed.{u} K) :
    ⁅x,y⁆ = tr (diff x.right.toAdd y.left.toAdd - diff y.right.toAdd x.left.toAdd) := by
  apply mul_right_cancel (b := y*x)
  rw [show ⁅x,y⁆ * (y*x) = x*y by rw [commutatorElement_def]; group]
  apply SemidirectProduct.ext
  · apply toAdd.injective
    change x.left.toAdd + shift x.right.toAdd y.left.toAdd =
      (diff x.right.toAdd y.left.toAdd - diff y.right.toAdd x.left.toAdd) +
        shift 0 (y.left.toAdd + shift y.right.toAdd x.left.toAdd)
    rw [shift_zero]
    unfold diff
    abel
  · change x.right * y.right = 1 * (y.right * x.right)
    rw [one_mul,mul_comm]

theorem tr_comm (x : M.{u} K) (y : Seed.{u} K) :
    ⁅tr x,y⁆ = tr (-diff y.right.toAdd x) := by
  rw [comm]
  change tr (diff 0 y.left.toAdd - diff y.right.toAdd x) = _
  rw [show diff 0 y.left.toAdd = 0 by rw [diff,shift_zero,sub_self],zero_sub]

omit [NeZero (2 : K)] in
theorem diff_triple (a b c : V.{u} K) (m : M.{u} K) : diff a (diff b (diff c m)) = 0 := by
  apply ULift.ext
  ext <;> simp [diff,shift]

omit [NeZero (2 : K)] in
theorem diff_neg (a : V.{u} K) (m : M.{u} K) : diff a (-m) = -diff a m := by
  apply ULift.ext
  ext <;> simp [diff,shift]
  ring

omit [NeZero (2 : K)] in
theorem diff_sub (a : V.{u} K) (m n : M.{u} K) : diff a (m-n) = diff a m - diff a n := by
  rw [sub_eq_add_neg,sub_eq_add_neg,← diff_neg]
  unfold diff
  rw [shift_add]
  abel

theorem class_le (K : Type) [Field K] [NeZero (2 : K)] (x y z t : Seed.{u} K) :
    ⁅⁅⁅x,y⁆,z⁆,t⁆ = 1 := by
  rw [comm x y,tr_comm,tr_comm,diff_neg,diff_sub,diff_sub,diff_triple,diff_triple,
    sub_self,neg_zero,neg_zero]
  rfl

theorem fails (K : Type) [Field K] [NeZero (2 : K)] : Small.Fails (Seed.{u} K) := by
  let w : Seed.{u} K := ⟨1,ofAdd ⟨1⟩⟩
  refine ⟨tr ⟨1,0,0⟩,w,?_⟩
  rw [tr_comm,tr_comm]
  intro h
  have hh := congrArg (fun x : Seed.{u} K => x.left.toAdd.down.2.2) h
  change (-diff (ULift.up 1) (-diff (ULift.up 1) (⟨1,0,0⟩ : M.{u} K))).down.2.2 = 0 at hh
  simp [diff,shift] at hh

#print axioms class_le
#print axioms fails
#print axioms linear
end
end IU.Root.Ch17.JointGroups.Boundary.Truncated
