import CohenInternal.Closure
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Listing.Path (timeD eqD)

theorem childrenD (W : Real M) (i : Num C I) (t : V C F) (y : V C K) :
    D C (fun z => Draw W (I z) (fun r => M.mem (push (F z) (I z) r) (K z))) := by
  let a := (bitD (RV.const W) i).eq (Num.const 1)
  apply D.and
  · apply D.imp a
    apply D.allN
    apply D.exR
    let k := (Num.norm (V.last C)).up
    let u := RV.view (V.last C.up)
    apply D.and (boundD u k)
    apply allR
    let r := RV.view (V.last C.up.up)
    exact ((pushD t.up.up.up i.up.up.up r).mem y.up.up.up).neg.imp (openD u.up k.up r)
  apply D.imp a.neg
  apply D.exR
  let b := RV.view (V.last C)
  apply D.and (denseD b)
  apply allR
  let r := RV.view (V.last C.up)
  exact (allOpenD b.up r).imp ((pushD t.up.up i.up.up r).mem y.up.up)

theorem fullD (W : Real M) (n : Num C I) {E : N M → M.obj → Prop}
    (d : ∀ {Γ : Type u} {C : Ctx M Γ} {J : Γ → N M} {U : Γ → M.obj},
      Num C J → V C U → D C (fun z => E (J z) (U z))) :
    D C (fun z => Full W (I z) (E (I z))) := by
  apply D.ex
  let g := V.last C
  apply D.and ((V.const M.empty).mem (cutD g (Num.const 0)))
  apply D.and
  · apply D.allN
    let i := Num.norm (V.last C.up)
    apply D.imp (i.lt n.up.up)
    apply D.all
    let t := V.last C.up.up
    exact (t.mem (cutD g.up.up i.up)).imp (childrenD W i.up t (cutD g.up.up i.up.s))
  apply D.all
  let t := V.last C.up
  exact (t.mem (cutD g.up n.up.up)).imp (d n.up.up t)

/-- Uniform first-order definition allowing the tuple to vary. -/
theorem banksD (A : Real M) (n : N M) (t : V C F) (i : Num C I) :
    RV C (fun γ => bank A (F γ) n (I γ)) := by
  apply RV.view
  apply V.pick (V.const _)
  apply D.ex
  let g := V.last C.up
  apply D.and _ ((V.last C).up.eq (timeD g i.up.up).v)
  apply D.and (eqD (timeD g (Num.const 0)) (RV.const _))
  apply D.allN
  let j := Num.norm (V.last C.up.up)
  let w := Num.const (A:=C.up.up.up) (tab n fun q => q)
  exact (j.lt i.up.up.up).imp (eqD (timeD g.up j.s)
    ((timeD g.up j).join (timeD t.up.up.up (w.look j))))

variable {x y z r : Γ → Real M}

theorem recoverD (a : RV C x) (b : RV C y) (t : RV C z) (u : RV C r) :
    D C (fun i => Recover (x i) (y i) (z i) (r i)) := by
  apply allR; apply allR
  let v := (RV.view (V.last C)).up
  let s := RV.view (V.last C.up)
  let X := b.up.up.join u.up.up
  let Y := a.up.up.join v
  exact (D.TLe v X).imp ((D.TLe s X).imp ((mlD Y s).imp
    ((D.TLe t.up.up (Y.join s)).imp (D.TLe t.up.up Y))))

theorem mixedD (a : RV C x) (b : RV C y) (t : RV C z) (u : RV C r) :
    D C (fun i => Mixed (x i) (y i) (z i) (r i)) := by
  apply allR
  let v := RV.view (V.last C)
  let f := b.up.join t.up
  exact (D.TLe v f).imp ((D.TLe v b.up).neg.imp (recoverD a.up f v u.up))

theorem categoryD (a : RV C x) (b : RV C y) (t : RV C z) :
    D C (fun i => Category (x i) (y i) (z i)) := by
  apply allR; apply allR
  let v := (RV.view (V.last C)).up
  let s := RV.view (V.last C.up)
  let X := b.up.up.join t.up.up
  exact (D.TLe v X).imp ((D.TLe s X).imp
    ((mlD (a.up.up.join v) s).imp (D.TLe (v.join s) b.up.up)))

end CohenWords.Internal
