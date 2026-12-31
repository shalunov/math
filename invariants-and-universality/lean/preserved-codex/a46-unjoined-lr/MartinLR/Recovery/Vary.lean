import MartinLR.Recovery.Contrast
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {I J K : Γ → N M} {C : Γ → Real M}

open FirstJump.Coding.Internal (Later finite_later Binary)
variable {o R R' u' r' s' y' : Real M} {e g m : N M} {R₀ T Y : Γ → Real M}

open FirstJump
variable {β C₀ τ μ : Real M → Real M}

variable {E : Real M} {Φ : Real M → M.obj} {A₀ : AddressOrder M} {H : Real M → Prop}
variable {φ : Real M → Real M}
open FirstJump.Majorants.Internal (Event liveD)
open FirstJump.Coding.Internal (v Clock)

variable {X Y₀ Z : Γ → Real M} {N₀ P₀ K₀ L₀ M₀ : Γ → N M}

theorem event_var (E : Real M) (k : Num A K) (x : RV A R₀) (c : RV A C)
    (y : RV A Y) (s : RV A T) :
    D A (fun t => Event E (R₀ t) (C t) (K t) (Y t) (T t)) := by
  apply D.exN
  let w := Num.norm (V.last A)
  exact (liveD E x.up c.up k.up w).and
    ((inCylD y.up w.hi.hi.lo).and (inCylD s.up w.hi.hi.hi))

theorem passed_var (d : ProjectionData Φ A₀ H E i φ β C₀ τ μ) (q : Clock a)
    (x : RV A X) (z : RV A Z) (b : RV A Y₀) (n : Num A N₀) (p : Num A P₀)
    (R : RV A R₀) (s : RV A T) :
    D A (fun j => Passed E β C₀ a (X j) (Z j) (Y₀ j) i (N₀ j) (P₀ j) (R₀ j) (T j)) := by
  apply allR
  let y := RV.view (V.last A)
  apply D.imp (moveD (evenD (evenD R.up)) (oddD (evenD R.up)) y z.up)
  apply aeD (A:=A.up) (P:=fun j u =>
    let v := Coding.Internal.v a (X j.1) (R₀ j.1)
    Event E (β v) (C₀ v) (chartRow i (S (N₀ j.1)))
      (join (join (view M j.2) (Y₀ j.1)) (conditioned (P₀ j.1) u)) (T j.1))
  let u := RV.view (V.last A.up.up.up)
  let t := Coding.Internal.vD (FnV.fixed q.inside) x.up.up.up.up R.up.up.up.up
  let v := (Num.const (cp (hi (lo i)) (hi i))).cp n.s
  exact event_var E v.up.up.up.up (d.source.bases.graph t) (d.source.charts.graph t)
    ((y.up.up.up.join b.up.up.up.up).join (conditionedD p.up.up.up.up u)) s.up.up.up.up

theorem accepted_var (d : ProjectionData Φ A₀ H E i φ β C₀ τ μ) (q : Clock a)
    (x : RV A X) (z : RV A Z) (b : RV A Y₀) (n : Num A N₀) (k : Num A K₀)
    (m : Num A M₀) (l : Num A L₀) (R : RV A R₀) (s : RV A T) :
    D A (fun j => Accepted E β C₀ a (X j) (Z j) (Y₀ j) i (N₀ j) (K₀ j) (M₀ j) (L₀ j)
      (R₀ j) (T j)) := by
  let v := l.look (cylD (evenD R) m)
  exact (v.lo.eq (Num.const _)).and ((v.hi.lo.eq k).and (passed_var d q x z b n v.hi R s))

theorem truePriceD (d : ProjectionData Φ A₀ H E i φ β C₀ τ μ) (q : Clock a)
    (x : RV A X) (z : RV A Z) (b : RV A Y₀) (n : Num A N₀) (w : Num A I)
    (k : Num A K₀) (m : Num A M₀) (l : Num A L₀) :
    D A (fun j => TruePrice E β C₀ a (X j) (Z j) (Y₀ j) i (N₀ j) (I j) (K₀ j)
      (M₀ j) (L₀ j)) := by
  apply D.exR
  let U := RV.view (V.last A)
  apply D.and (boundD U (Num.const _))
  apply allR
  let v := RV.view (V.last A.up)
  exact (accepted_var d q x.up.up z.up.up b.up.up n.up.up k.up.up m.up.up l.up.up
    (conditionedD w.up.up (evenD v)) (oddD v)).neg.imp (openD U.up (Num.const _) v)

end Triangle
end MartinLR.Recovery
