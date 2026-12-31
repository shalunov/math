import MartinLR.Transfer.NumericExclusion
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

theorem allF (d : IU823FO.D A.up (fun z => P' z.1 (val M z.2))) :
    IU823FO.D A (fun z => ∀ f, Inside f → P' z f) := by
  simp only [allInside]
  apply IU823FO.D.all
  exact (IU823FO.D.graph (FnV.rd (V.last A)) (V.last A)).imp d

theorem exF (d : IU823FO.D A.up (fun z => P' z.1 (val M z.2))) :
    IU823FO.D A (fun z => ∃ f, Inside f ∧ P' z f) := by
  apply (allF (P':=fun z f => ¬P' z f) d.neg).neg.congr
  intro z
  simp only [not_forall,not_not,exists_prop]

theorem sheetD (a : FnV A W) (f : FnV A V₀) (r : RV A R₂) (y : RV A R₃) :
    IU823FO.D A (fun z => Sheet K (W z) (V₀ z) (R₂ z) (R₃ z)) := by
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  let t := valueD (a.up.call i) y.up y.up
  apply IU823FO.D.and
  · exact IU823FO.D.allN ((liveD t).imp
      (mapsD (TLe.refl K) t.hi (f.up.call i) r.up y.up))
  apply IU823FO.D.allN
  apply IU823FO.D.imp
  · exact IU823FO.D.allN ((j.lt (a.up.call i).lo.up).imp
      (touchesD (valueD (a.up.up.call j) y.up.up y.up.up) i.up).neg)
  exact equalD (laneD i r.up) (laneD i y.up)

theorem historyNumD (a : FnV A W) (f : FnV A V₀) (m : Num A I)
    (r : RV A R₂) (y : RV A R₃) :
    IU823FO.D A (fun z => History K (W z) (V₀ z) (I z) (R₂ z) (R₃ z)) := by
  let j := Num.norm (V.last A)
  let g := valueD (a.up.call j) r.up y.up
  let l := Num.norm (V.last A.up)
  let u := Num.norm (V.last A.up.up)
  let p := valueD (a.up.up.up.call u) r.up.up.up y.up.up.up
  apply IU823FO.D.allN
  apply (j.le m.up).imp
  apply (liveD g).imp
  apply ((j.lt m.up).imp (mapsD (TLe.refl K) g.hi (f.up.call j) r.up y.up)).and
  apply IU823FO.D.allN
  apply (earlierD g.hi.up l).imp
  apply IU823FO.D.imp
  · exact IU823FO.D.allN ((u.lt j.up.up).imp (touchesD p l.up).neg)
  exact equalD (laneD l r.up.up) (laneD l y.up.up)

theorem pinnedD (a : FnV A W) (f : FnV A V₀) :
    IU823FO.D A (fun z => Pinned K (W z) (V₀ z)) := by
  let o := (RV.view (V.last A)).up.up
  let r := (RV.view (V.last A.up)).up
  let t := RV.view (V.last A.up.up)
  let m := Num.norm (V.last A.up.up.up)
  let y := RV.view (V.last A.up.up.up.up)
  apply IU823FO.D.allR;apply IU823FO.D.allR;apply IU823FO.D.allR
  apply (mlD o r).imp
  apply (sheetD (K:=K) a.up.up.up f.up.up.up r t).imp
  apply IU823FO.D.allN
  let b := a.up.up.up.up
  let g := f.up.up.up.up
  apply (historyNumD (K:=K) b g m r.up t.up).and
  apply IU823FO.D.allR
  apply (historyNumD (K:=K) b.up g.up m.up r.up.up y).imp
  exact (valueD (b.call m).up r.up.up y).eq (valueD (b.call m).up t.up.up t.up.up)
end Numeric

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer
