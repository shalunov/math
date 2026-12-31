import Directed.VarianceScale
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
variable {r u v y₀ L : N M}
variable {p₁ p₂ p₃ p₄ : Γ → N M}
local instance : Std.Associative (times (M:=M)) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (times (M:=M)) := ⟨times_comm⟩
local infixl:70 " ⋆ " => times

def side (f : Fn M) (j i v : N M) (X : Real M) (m r : N M) :=
  amt (fun y => bit y m = r ∧ cell f j i v y) X m (span f j)

def factor (a : Bool) (f : Fn M) (j i v : N M) (X : Real M) (m : N M) :=
  if a then ev (plus (sqr (side f j i v X m 0)) (sqr (side f j i v X m 1)))
  else sqr (overlap f j i v X m)

/-- The ratio of the two products multiplies the successive conditional
second moments of the one-bit likelihood increments. -/
def expense (a : Bool) (f : Fn M) (j i v : N M) (X : Real M) (m : N M) :=
  iter 1 (fun d w => w ⋆ factor a f j i v X d) m

theorem sideD (h : Inside f) (d : Num A p) (u : Num A q) (v : Num A p₁)
    (a : RV A x) (m : Num A p₂) (r : N M) :
    Num A (fun w => side f (p w) (q w) (p₁ w) (x w) (p₂ w) r) := by
  apply measureD (P:=fun w => onBlock
    (fun y => bit y (p₂ w) = r ∧ cell f (p w) (q w) (p₁ w) y) (x w) (p₂ w)) (spanD h d)
  let z := RV.view (V.last A.up)
  exact (agreeD a.up.up z m.up.up).and
    (((bitD z m.up.up).eq (Num.const r)).and (cellD h d.up.up u.up.up v.up.up z))

theorem factorD (h : Inside f) (e : Bool) (d : Num A p) (u : Num A q) (v : Num A p₁)
    (a : RV A x) (m : Num A p₂) :
    Num A (fun w => factor e f (p w) (q w) (p₁ w) (x w) (p₂ w)) := by
  cases e
  · exact sqrD (overlapD h d u v a m)
  have t := (sqrD (sideD h d u v a m 0)).add (sqrD (sideD h d u v a m 1))
  exact t.add t

theorem expenseD (h : Inside f) (e : Bool) (d : Num A p) (u : Num A q) (v : Num A p₁)
    (a : RV A x) (m : Num A p₂) :
    Num A (fun w => expense e f (p w) (q w) (p₁ w) (x w) (p₂ w)) :=
  Num.iter (s:=fun w d y => y ⋆ factor e f (p w) (q w) (p₁ w) (x w) d)
    (Num.const 1) m (timesD (Num.norm (V.last A.up))
      (factorD h e d.up.up u.up.up v.up.up a.up.up (Num.norm (V.last A)).up))

theorem expense_step (h : Inside f) (e : Bool) (j i v : N M) (X : Real M) :
    Step (fun d w => w ⋆ factor e f j i v X d) :=
  fun a b => timesD b (factorD h e (Num.const _) (Num.const _) (Num.const _) (RV.const _) a)

theorem expense_zero (h : Inside f) (e : Bool) (j i v : N M) (X : Real M) :
    expense e f j i v X 0 = 1 := iter_zero _ (expense_step h e j i v X)

theorem expense_s (h : Inside f) (e : Bool) (j i v : N M) (X : Real M) (m : N M) :
    expense e f j i v X (S m) = expense e f j i v X m ⋆ factor e f j i v X m :=
  iter_succ _ (expense_step h e j i v X) m

end Predictor

end Directed
