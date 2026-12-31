import Edge.Rigid.Resolution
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

open Directed.Design
open RR.Internal.Reading
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic)
variable {X Y E O L : Real M} {α : Fn M}
variable {x₀ y₀ z₀ : Γ → Real M}
set_option maxHeartbeats 300000

inductive TapeKind
  | label | left | right
open TapeKind

def coordinate (p : TapeKind) (Y U V : Real M) :=
  match p with
  | .label => Y
  | .left => U
  | .right => V

theorem coordD (p : TapeKind) (y : RV A x₀) (u : RV A y₀) (v : RV A z₀) :
    RV A (fun t => coordinate p (x₀ t) (y₀ t) (z₀ t)) := by
  cases p
  · exact y
  · exact u
  exact v

namespace Task
variable (T : Task M)

def key (p : TapeKind) (m : N M) (R Z : Real M) :=
  match p with
  | .label => rankAt m R
  | .left => rankAt m Z
  | .right => numeral (letters M) (T.image (draws R) (draws Z)) m

theorem keyD (p : TapeKind) (m : N M) (x : RV A x₀) (z : RV A y₀) :
    Num A (fun t => T.key p m (x₀ t) (y₀ t)) := by
  cases p
  · exact Directed.Product.partD x (Num.const _)
  · exact Directed.Product.partD z (Num.const _)
  exact numeralD _ (tailV (expandD _ x) (expandD _ z) _ _ _) (Num.const _)

def possible (p : TapeKind) (r s m x i a : N M) :=
  a < T.prime ∧ ∃ R Z Y U V, NonDyadic R ∧ T.key p m R Z = x ∧
    T.scopedAt r s R Z Y U V ∧ Directed.At (coordinate p Y U V) i a

theorem possibleD (p : TapeKind) (r s m : N M)
    (x : Num A I₁) (i : Num A I₂) (a : Num A I₃) :
    D A (fun t => T.possible p r s m (I₁ t) (I₂ t) (I₃ t)) := by
  apply (a.lt (Num.const _)).and
  apply D.exR
  apply D.exR
  apply D.exR
  apply D.exR
  apply D.exR
  let R := (RV.view (V.last A)).up.up.up.up
  let Z := (RV.view (V.last A.up)).up.up.up
  let Y := (RV.view (V.last A.up.up)).up.up
  let U := (RV.view (V.last A.up.up.up)).up
  let W := RV.view (V.last A.up.up.up.up)
  exact (ndR R).and (((T.keyD p m R Z).eq x.up.up.up.up.up).and
    ((T.scopedD r (Num.const s) R Z Y U W).and (Directed.atD
      (coordD p Y U W) i.up.up.up.up.up a.up.up.up.up.up)))

def value (p : TapeKind) (r s m x i : N M) :=
  let y := minim (T.possible p r s m x i)
  if y < T.prime then y else 0

theorem values (p : TapeKind) (r s m : N M) : Matrix (T.value p r s m) := by
  intro Γ A X I x i
  let y := minD (P:=fun z => T.possible p r s m (X z) (I z))
    (T.possibleD p r s m x.up i.up (Num.norm (V.last A)))
  exact Num.cond (y.lt (Num.const _)) y (Num.const _)

theorem bounded (p : TapeKind) (r s m x i : N M) : T.value p r s m x i < T.prime := by
  dsimp only [value]
  split
  · assumption
  exact T.prime_pos

end Task
end Edge.Rigid
