import Edge.Rigid.OutcomeD
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

variable {X Y : Γ → Real M} {L K : Γ → Fn M} {I₇ I₈ : Γ → N M}

theorem locatedD (k : Num A I₁) (m : N M) (d : Num A I₂) (r : Num A I₃) (l : FnV A L) :
    D A (fun z => Located (I₁ z) m (I₂ z) (I₃ z) (L z)) :=
  (numeralD (letters M) l (Num.const _)).eq
    ((timesD (numeralD (letters M) l k) d).add r)

theorem mismatchD (a : FnV A L) (b : FnV A K) (B : Real M) (n t i : N M) :
    D A (fun z => mismatch B n t i (L z) (K z)) := by
  have h : Inside (fun x => Directed.Product.answer (letters M).project B x n) :=
    (answerPC (letters M).projectPC (TLe.refl B) ident (kon n)).1
  exact (((FnV.fixed h).call (pastD a (turnD _ i a b) (Num.const n))).eq (Num.const t)).neg

theorem tailV (a : FnV A L) (b : FnV A K) (B : Real M) (i j : N M) :
    FnV A (fun z => tailAt B i j (L z) (K z)) :=
  turnD _ j a (translateD _ B a (turnD _ i a b))

theorem traceD (B : Real M) (n t i j m : N M)
    (k : Num A I₁) (d : Num A I₂) (P : Num A I₃) (Q : Num A I₄)
    (x : Num A I₅) (y : Num A I₆) (z : Num A I₇)
    (R : RV A X) (Z : RV A Y) :
    D A (fun w => Trace B n t i j (I₁ w) m (I₂ w) (I₃ w) (I₄ w) (I₅ w) (I₆ w) (I₇ w) (X w) (Y w)) := by
  let g := letters M
  have a : FnV A (fun z => Directed.Product.expand g (X z)) := expandD g R
  have b : FnV A (fun z => Directed.Product.expand g (Y z)) := expandD g Z
  exact (mismatchD a b B n t i).and (((numeralD g a k).eq P).and (((numeralD g b k).eq Q).and
    ((locatedD k m d x a).and ((locatedD k m d y b).and (locatedD k m d z (tailV a b B i j))))))

theorem alignedD (B : Real M) (n t i j m : N M)
    (k : Num A I₁) (d : Num A I₂) (P : Num A I₃) (Q : Num A I₄) (a : IU823FO.V A W) :
    D A (fun w => Aligned B n t i j (I₁ w) m (I₂ w) (I₃ w) (I₄ w) (array M (W w))) := by
  let x := (Num.norm (V.last A)).up
  let y := Num.norm (V.last A.up)
  let r := arrayD a.up.up x y
  apply D.allN
  apply D.allN
  apply D.imp (x.lt d.up.up)
  apply D.imp (y.lt d.up.up)
  apply D.and (r.lt d.up.up)
  apply D.exR
  apply D.exR
  exact traceD B n t i j m k.up.up.up.up d.up.up.up.up P.up.up.up.up Q.up.up.up.up
    x.up.up y.up.up r.up.up (RV.view (V.last A.up.up)).up (RV.view (V.last A.up.up.up))

end Edge.Rigid
