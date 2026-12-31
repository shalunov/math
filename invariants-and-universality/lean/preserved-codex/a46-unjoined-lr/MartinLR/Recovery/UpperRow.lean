import MartinLR.Recovery.Conditional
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

def Passed (E : Real M) (β C₀ : Real M → Real M) (a : Fn M)
    (x z b : Real M) (i n p : N M) (R t : Real M) :=
  ∀ y, Moves R y z → AE fun u => Event E (β (Coding.Internal.v a x R)) (C₀ (Coding.Internal.v a x R))
    (chartRow i (S n)) (join (join y b) (conditioned p u)) t

theorem eventD (E : Real M) (k : N M) {B : Γ → Real M}
    (x : RV A R₀) (c : RV A C) (y : RV A Y) (s : RV A B) :
    D A (fun t => Event E (R₀ t) (C t) k (Y t) (B t)) := by
  apply D.exN
  let w := Num.norm (V.last A)
  exact (liveD E x.up c.up (Num.const _) w).and
    ((inCylD y.up w.hi.hi.lo).and (inCylD s.up w.hi.hi.hi))

theorem passedD (d : ProjectionData Φ A₀ H E i φ β C₀ τ μ) (q : Clock a)
    (x z b : Real M) (n : N M) (p : Num A I) (R : RV A R₀) (s : RV A T) :
    D A (fun j => Passed E β C₀ a x z b i n (I j) (R₀ j) (T j)) := by
  apply allR
  let y := RV.view (V.last A)
  apply D.imp (moveD (evenD (evenD R.up)) (oddD (evenD R.up)) y (RV.const z))
  apply aeD (A:=A.up) (P:=fun j u => Event E (β (Coding.Internal.v a x (R₀ j.1))) (C₀ (Coding.Internal.v a x (R₀ j.1)))
    (chartRow i (S n)) (join (join (view M j.2) b) (conditioned (I j.1) u)) (T j.1))
  let u := RV.view (V.last A.up.up.up)
  let t := Coding.Internal.vD (FnV.fixed q.inside) (RV.const x) R.up.up.up.up
  exact eventD E _ (d.source.bases.graph t) (d.source.charts.graph t)
    ((y.up.up.up.join (RV.const b)).join (conditionedD p.up.up.up.up u)) s.up.up.up.up

theorem shift_identify (u : Shift R (join y (join z b))) (q : MartinLof x y)
    (p : Moves R r z) : y = join r b := by
  have t := (lift_join ..).mp u
  rw [even_join,odd_join] at t
  rw [←join_parts y] at q
  have l := move_functional t.1 p (vanLambalgen.mp q).1
  exact (join_parts y).symm.trans (by rw [l,t.2])

end Triangle
end MartinLR.Recovery
