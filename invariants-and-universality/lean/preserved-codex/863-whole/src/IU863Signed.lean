import IU863Products
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


open Lean.Grind.Ring.OfSemiring

def Z (M : Model.{u}) := Q (N M)

scoped instance zRing : Lean.Grind.CommRing (Z M) := inferInstanceAs (Lean.Grind.CommRing (Q (N M)))
scoped instance zLE : LE (Z M) := inferInstanceAs (LE (Q (N M)))
scoped instance zLT : LT (Z M) := inferInstanceAs (LT (Q (N M)))
scoped instance zPre : Std.IsPreorder (Z M) := inferInstanceAs (Std.IsPreorder (Q (N M)))
theorem zInd {B : Z M → Prop} (h : ∀ x, B (Q.mk x)) (t : Z M) : B t :=
  Q.ind (β:=B) h t

def num (a : N M) : Z M := toQ a
def dif (a b : N M) : Z M := Q.mk (a,b)

theorem difLe (a b c d : N M) : dif a b ≤ dif c d ↔ plus a d ≤ plus b c := Iff.rfl
theorem difEq (a b c d : N M) : dif a b = dif c d ↔ plus a d = plus b c := by
  constructor
  · intro e
    have p := (difLe _ _ _ _).mp (show dif a b ≤ dif c d by rw [e]; exact Std.IsPreorder.le_refl _)
    have q := (difLe _ _ _ _).mp (show dif c d ≤ dif a b by rw [e]; exact Std.IsPreorder.le_refl _)
    rw [comm c,comm d] at q
    exact anti p q
  intro e
  apply Quot.sound
  refine ⟨0,?_⟩
  change plus (plus a d) 0 = plus (plus b c) 0
  rw [e]

scoped instance zLaw : Std.LawfulOrderLT (Z M) where
  lt_iff _ _ := Iff.rfl

scoped instance zLin : Std.IsLinearOrder (Z M) where
  le_refl := Std.IsPreorder.le_refl
  le_trans := Std.IsPreorder.le_trans
  le_total := by
    intro x y
    induction x using zInd with | _ x
    induction y using zInd with | _ y
    obtain ⟨a,b⟩ := x; obtain ⟨c,d⟩ := y
    change dif a b ≤ dif c d ∨ dif c d ≤ dif a b
    rw [difLe,difLe,comm c b,comm d a]
    exact Std.IsLinearPreorder.le_total _ _
  le_antisymm := by
    intro x y
    induction x using zInd with | _ x
    induction y using zInd with | _ y
    obtain ⟨a,b⟩ := x; obtain ⟨c,d⟩ := y
    change dif a b ≤ dif c d → dif c d ≤ dif a b → dif a b = dif c d
    rw [difLe,difLe,difEq,comm c b,comm d a]
    exact anti

scoped instance zOrdered : Lean.Grind.OrderedRing (Z M) :=
  @instOrderedRingQOfLawfulOrderLTOfExistsAddOfLT (N M) _ _ _ _ _ _ natApart

theorem nle : num n ≤ num m ↔ n ≤ m := toQ_le
theorem nltZ : num n < num m ↔ n < m := toQ_lt
theorem neqZ : num n = num m ↔ n = m := ⟨toQ_inj,congrArg num⟩
theorem n0 : num (0 : N M) = 0 := toQ_zero
theorem n1 : num (1 : N M) = 1 := toQ_ofNat 1
theorem nn (a : N M) : 0 ≤ num a := by rw [← n0,nle]; exact zle _
theorem nadd (a b : N M) : num (plus a b) = num a + num b := toQ_add _ _
theorem nmul (a b : N M) : num (times a b) = num a * num b := toQ_mul _ _
theorem ns (a : N M) : num (S a) = num a + 1 := by
  have e := nadd a 1
  rw [n1,show (1 : N M) = S 0 from rfl,ps,p0] at e
  exact e
theorem ndif (a b : N M) : dif a b = num a - num b := by
  change dif a b = dif (plus a 0) (plus b 0)
  rw [p0,p0]

theorem square (a : Z M) : 0 ≤ a * a := by
  simpa only [Lean.Grind.Semiring.pow_two] using Lean.Grind.OrderedRing.sq_nonneg (a:=a)

theorem poly (a b : Z M) : (a+b)*(a+b) ≤ 2*(a*a+b*b) := by
  have h := square (a-b)
  grind
end IU863.Labels.Walsh
end
