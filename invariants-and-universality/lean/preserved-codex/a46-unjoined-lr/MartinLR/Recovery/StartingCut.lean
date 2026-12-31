import MartinLR.Recovery.NumericalCut
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

open Listing.Lottery.Shift
variable {h : Real M}

open Listing.Lottery (Coins pile pile_card)
open Listing.Lottery.Grid (digit digit_get digitD draw_design)
open Listing.Lottery.Shift.Energy (Measured Window point_eq point_id pointD)
open FirstJump.Coding.Internal (fair)
variable {φ : Real M → N M} {δ : N M}

def HighStart (H : N M → Real M → N M → Fn M) (d : N M) (h : Real M)
    (n p : N M) (z : Real M) :=
  ∃ x r, Later fun k => startCut H (vd (strong H) d x r) h n p k z

theorem start_laterD (a : GridDef H) (y : RV A Y) (h : Real M)
    (n : Num A I) (p : Num A J) (z : RV A X) :
    D A (fun v => Later fun k => startCut H (Y v) h (I v) (J v) k (X v)) := by
  apply D.exN
  apply D.allN
  let k := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.le k).imp
    (startCutD a y.up.up h n.up.up p.up.up k z.up.up)

theorem highStart_price (ad : AD M) (a : GridDef H) (d : N M)
    (v : ∀ x r, FiniteSum H (vd (strong H) d x r) h) (p j : N M) :
    Later fun n => Thin (HighStart H d h n p) j := by
  let s := strong H
  let b := wordCap (ev (pos s d))
  let y := stateParent s d
  let P := fun i => Low H (y i) h (plus p (S (plus j (S i))))
  have c := strong_clock a
  have t : Binary P := fun i n =>
    lowD a (stateD (FnV.fixed c.inside) (Num.const _) i) (RV.const _)
      ((Num.const p).add ((Num.const _).add i.s).s) n
  have u (i : N M) (_ : i < b) : Later (P i) :=
    vanishing a (v (stateX i) (stateR i)) _
  apply (finite_later t b u).map
  intro n l
  let F := fun i z => i < b ∧ Later fun k => startCut H (y i) h n p k z
  have f : ChoiceDef M F := fun i z => (i.lt (Num.const _)).and
    (start_laterD a (stateD (FnV.fixed c.inside) (Num.const _) i) h
      (Num.const n) (Num.const p) z)
  have t (i : N M) : Thin (F i) (plus j (S i)) := by
    by_cases e : i < b
    · exact (startCut_price ad a (l i e)).sub fun _ b => b.2
    exact empty_price (fun _ b => e b.1) _
  apply (thin_sum ad f t).sub
  rintro z ⟨x,r,q⟩
  refine ⟨stateWord s d x r,(state_rep c d x r).1,?_⟩
  unfold y s
  rwa [(state_rep c d x r).2.1]

end MartinLR.Recovery.Hidden
