import Edge.Rigid.Witness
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

structure Task (M : Model.{u}) where
  B : Real M
  O : Real M
  P : Real M
  E : Real M
  α : Fn M
  i : N M
  j : N M
  n : N M
  t : N M
  e : N M
  k : N M
  l : N M
  m : N M
  bitVal : t ≤ 1
  code : Computes (bit P) α

variable {D₁ : Task M}

def asName (v : Fn M) := name (letters M).project v

theorem asNameD {L : Γ → Fn M} (a : FnV A L) : RV A (fun z => asName (L z)) := by
  apply FnV.tape
  let k := Num.norm (V.last A)
  let r := k.lo.lo
  let p := k.lo.hi
  let x := a.up.call r.lo
  let y := FnV.fixed (A:=A.up) (compDiv (Null M)).1
  let d := Num.cond (r.lo.hi.eq (Num.const 0)) x (y.call x).lo
  let z := (FnV.fixed (letters M).projectPC.inside).call
    (r.cp (a.up.call ((r.cp p.lo).cp (Num.const 0))))
  exact Num.cond (k.hi.eq (Num.const _)) (Num.cond (r.hi.le (Num.const _))
    (Num.cond (z.eq p.hi) (Num.const _) (Num.const _))
    (Num.cond (d.eq p) (Num.const _) (Num.const _))) (y.call a).hi

theorem ndR : Region M NonDyadic := by
  intro Γ A x h
  apply D.allN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact D.and (D.exN ((i.le j).and ((bitD h.up.up j).eq (Num.const 0))))
    (D.exN ((i.le j).and ((bitD h.up.up j).eq (Num.const 1))))

namespace Task
variable (D₁ : Task M)

def prime := (design M).prime (cp D₁.n D₁.t)
def oracle (v : Fn M) := join (join D₁.O (join D₁.B (asName v))) D₁.E
def image (u v : Fn M) := tailAt D₁.B D₁.i D₁.j u v

def matchAt (X W R Y U V : Real M) :=
    atom D₁.e D₁.P Y R ∧ clean D₁.e D₁.P D₁.α D₁.k Y ∧
    Implements X D₁.l (bit U) ∧ Implements W D₁.m (bit V) ∧ Directed.Difference D₁.prime Y U V

def success (R : Real M) (v : Fn M) :=
  NonDyadic R ∧ mismatch D₁.B D₁.n D₁.t D₁.i (draws R) v ∧
  ∃ Y U V, D₁.matchAt (D₁.oracle v) (D₁.oracle (D₁.image (draws R) v)) R Y U V

theorem matchD {X W R Y U V : Γ → Real M}
    (x : RV A X) (w : RV A W) (r : RV A R) (y : RV A Y) (u : RV A U) (v : RV A V) :
    D A (fun z => D₁.matchAt (X z) (W z) (R z) (Y z) (U z) (V z)) :=
  (atomD _ _ y r).and ((cleanR _ _ D₁.code y).and ((Program.implementsD x (Num.const _) u).and
    ((Program.implementsD w (Num.const _) v).and (Directed.differenceD (Num.const _) y u v))))

theorem oracleD {L : Γ → Fn M} (a : FnV A L) : RV A (fun z => D₁.oracle (L z)) :=
  ((RV.const _).join ((RV.const _).join (asNameD a))).join (RV.const _)

theorem successD (x : RV A x₀) (y : RV A y₀) :
    D A (fun z => D₁.success (x₀ z) (draws (y₀ z))) := by
  let r := expandD (letters M) x
  let v := expandD (letters M) y
  apply (ndR x).and
  apply (mismatchD r v _ _ _ _).and
  apply D.exR
  apply D.exR
  apply D.exR
  exact D₁.matchD (D₁.oracleD v).up.up.up (D₁.oracleD (tailV r v _ _ _)).up.up.up
    x.up.up.up (RV.view (V.last A)).up.up (RV.view (V.last A.up)).up (RV.view (V.last A.up.up))

end Task
end Edge.Rigid
