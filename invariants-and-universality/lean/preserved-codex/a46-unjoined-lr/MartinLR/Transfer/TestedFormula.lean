import MartinLR.Transfer.PriceFormula
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}
namespace Forecast
variable {R R'₀ : Real M} {R₂ R₃ : Γ → Real M} {δ : Fn M} {V' : N M → Move M}
variable {R₄ R₅ : Γ → Real M}
variable {d₁ x₁ : Real M} {E : Real M → Prop} {e₁ : N M}
variable (L : Reports.Slots x₁ d₁ E e₁)
open IU8114.Finite
variable {F : Real M} {name : N M}
namespace Numeric
variable {P : N M → Prop} {W V₀ : Γ → Fn M}

variable {K₀ : Real M}
variable {P' : Γ → Fn M → Prop}
variable {I₁ I₂ I₃ I₄ I₅ : Γ → N M}

theorem earlierBitD (o : BitOrder M) (a : RV A R₂) (b : RV A R₃) :
    IU823FO.D A (fun z => o.Earlier (R₂ z) (R₃ z)) := by
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  apply IU823FO.D.exN
  refine IU823FO.D.and ?_ (((IU821FO.bitD a.up i).eq (Num.const _)).and
    ((IU821FO.bitD b.up i).eq (Num.const _)))
  exact IU823FO.D.allN ((o.definable j i.up).imp
    ((IU821FO.bitD a.up.up j).eq (IU821FO.bitD b.up.up j)))

theorem strictD (o : BitOrder M) (a : FnV A W) (f : FnV A V₀) :
    IU823FO.D A (fun z => ∀ Z, Pool.StrictAtRandom o Z (Sheet K (W z) (V₀ z))) := by
  let v := (RV.view (V.last A)).up.up.up.up
  let x := (RV.view (V.last A.up)).up.up.up
  let b := (RV.view (V.last A.up.up)).up.up
  let y := (RV.view (V.last A.up.up.up)).up
  let t := RV.view (V.last A.up.up.up.up)
  apply IU823FO.D.allR;apply IU823FO.D.allR;apply IU823FO.D.allR
  apply IU823FO.D.allR;apply IU823FO.D.allR
  apply (mlD v b).imp
  apply (mlD v t).imp
  apply (earlierBitD o x b).imp
  apply (sheetD (K:=K) a.up.up.up.up.up f.up.up.up.up.up x y).imp
  exact (sheetD (K:=K) a.up.up.up.up.up f.up.up.up.up.up b t).imp (earlierBitD o y t)

theorem testedD (h : Full K) (a : FnV A W) :
    IU823FO.D A (fun z => Tested h (W z)) := by
  let f := FnV.rd (V.last A)
  apply allF
  exact (costD (K:=K) a.up f).and
    ((strictD (K:=K) (Hierarchy.order h).rows a.up f).and (pinnedD a.up f))

theorem scoreD (d : Num A I) (u : Num A H) {P : Γ → Prop} (p : IU823FO.D A P) :
    IU823FO.D A (fun z => score (I z) (H z) (P z)) := by
  let k := d.hi.hi.hi.lo
  let x := d.hi.hi.hi.hi.lo
  let y := d.hi.hi.hi.hi.hi
  let e := Num.cond (u.eq (Num.const 1)) x y
  let q := (((Num.const 0).lt x).and (x.le k)).iff (((Num.const 0).lt y).and (y.le k))
  exact ((Num.const _).lt d.hi.lo).and (((Num.const _).lt d.hi.hi.lo).and
    (((d.lo.eq d.hi.lo).imp (e.eq d.hi.hi.lo)).and (p.imp
      ((d.hi.lo.eq (Num.const _)).or ((d.lo.eq d.hi.lo).and
       (((k.eq (Num.const _)).and (e.eq (Num.const _))).or q.neg))))))

theorem readyD (a : FnV A W) (f : FnV A V₀) (g : RV A R₂) (y : RV A R₃)
    (name : Num A I) (m : Num A H) {P : Γ → Prop} (p : IU823FO.D A P) :
    IU823FO.D A (fun z => ReadyAt K (R₂ z) (R₃ z) (W z) (V₀ z) (I z) (H z) (P z)) := by
  let w := valueD (a.call m) y y
  apply (liveD w).and
  apply ((tagD w.hi).eq name).and
  apply (w.le (a.call m)).and
  apply ((Num.const 2).le w.hi.hi.hi.hi.lo).and
  let z := (RV.view (V.last A)).up.up.up
  let r := (RV.view (V.last A.up)).up.up
  let b := (RV.view (V.last A.up.up)).up
  let d := Num.norm (V.last A.up.up.up)
  let e := w.up.up.up.up
  let u := (f.call m).up.up.up.up
  apply IU823FO.D.allR;apply IU823FO.D.allR;apply IU823FO.D.allR;apply IU823FO.D.allN
  apply (mlD z r).imp
  apply (mapsD (TLe.refl K) e.hi u r y.up.up.up.up).imp
  apply (agreeD b g.up.up.up.up e).imp
  exact (possibleD (TLe.refl K) r b e.hi d).imp (scoreD d u p.up.up.up.up)
end Numeric

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer
