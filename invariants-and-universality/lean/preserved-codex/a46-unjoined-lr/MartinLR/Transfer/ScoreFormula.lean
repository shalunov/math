import MartinLR.Transfer.TestedFormula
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

theorem lanesD (s : Num A I) :
    Num A (fun z => Schedule.lanes (I z)) :=
  Energy.powD (Lottery.timesD (Num.const _) s)

theorem drawD (a : FnV A W) (f : FnV A V₀) (g : RV A R₂) (y : RV A R₃)
    (name : Num A I) (s : Num A H) (b : Num A U') :
    IU823FO.D A (fun z => Draw K (R₂ z) (R₃ z) (W z) (V₀ z) (I z) (H z) (U' z)) := by
  let l := (Num.norm (V.last A)).up
  let w := Num.norm (V.last A.up)
  let i := Num.norm (V.last A.up.up)
  let j := Num.norm (V.last A.up.up.up)
  let t := lanesD s.up.up
  let p := (w.up.look i).eq (Num.const 1)
  let x := valueD (a.up.up.up.call i) y.up.up.up y.up.up.up
  apply IU823FO.D.exN;apply IU823FO.D.exN
  apply (b.up.up.lt l).and
  apply ((Prediction.quotaD s.up.up).le (tallyD (A:=A.up.up) (P:=fun z => earns (asN M z.2)) p t)).and
  apply IU823FO.D.and
  · apply IU823FO.D.allN
    exact (i.lt t.up).imp (readyD (K:=K) a.up.up.up f.up.up.up g.up.up.up y.up.up.up name.up.up.up
      (l.up.add i) p)
  apply IU823FO.D.allN
  apply (liveD x).imp
  apply ((tagD x.hi).eq name.up.up.up).imp
  exact IU823FO.D.exN ((j.lt t.up.up).and ((l.up.up.add j).eq i.up))

theorem scoresD (a : FnV A W) (u : RV A R₄) (g : RV A R₂) (y : RV A R₃) :
    IU823FO.D A (fun z => Scores K (R₄ z) (R₂ z) (R₃ z) (W z)) := by
  let f := FnV.rd (V.last A)
  let b := (Num.norm (V.last A.up)).up.up.up.up
  let q := (Num.norm (V.last A.up.up)).up.up.up
  let r := (Num.norm (V.last A.up.up.up)).up.up
  let h := (Num.norm (V.last A.up.up.up.up)).up
  let j := Num.norm (V.last A.up.up.up.up.up)
  let s := Prediction.scaleD q r h
  have d : IU823FO.D A (fun z => ∀ f, Inside f → Computes (IU823FO.bit (R₄ z)) f →
      ∀ b, ∃ q r h j, b<q ∧ j<Prediction.draws (Prediction.scale q r h) ∧
        Draw K (R₂ z) (R₃ z) (W z) f (cp q (cp r (cp h j))) (Prediction.scale q r h) b) := by
    apply allF
    apply (IU823FO.D.comp u.up.bit f).imp
    apply IU823FO.D.allN;apply IU823FO.D.exN;apply IU823FO.D.exN
    apply IU823FO.D.exN;apply IU823FO.D.exN
    exact (b.lt q).and ((j.lt (Prediction.drawsD s)).and
      (drawD a.up.up.up.up.up.up f.up.up.up.up.up g.up.up.up.up.up.up y.up.up.up.up.up.up
        (q.cp (r.cp (h.cp j))) s b))
  exact d.congr fun _ => ⟨fun h f t => h f t.1 t,fun h f _ t => h f t⟩

theorem implD (u : RV A R₂) (e : Num A I) (a : FnV A W) :
    IU823FO.D A (fun z => Finite.Implements (R₂ z) (I z) (W z)) := by
  let i := (Num.norm (V.last A)).up
  let y := Num.norm (V.last A.up)
  apply IU823FO.D.allN;apply IU823FO.D.allN
  exact (IU8114.Program.evalD u.up.up e.up.up i y).iff ((a.up.up.call i).eq y)
end Numeric

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer
