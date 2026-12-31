import MartinLR.Recovery.MeanBound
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

def cutIndex (h z : Real M) (k : N M) := address (depth k) (insert h z)

def startCut (H : N M → Real M → N M → Fn M) (y h : Real M)
    (n p k : N M) (z : Real M) :=
  pow (depth k) < stretch (H n y (depth k) (cutIndex h z k)) p

def diffCut (H : N M → Real M → N M → Fn M) (d : N M) (h : Real M)
    (n p k : N M) (z : Real M) :=
  stretch (pow (depth k)) (width (strong H) d) <
    stretch (weights H d (S n) (depth k) (cutIndex h z k)) p

theorem cutIndexD (h : Real M) (z : RV A X) (k : Num A I) :
    Num A (fun v => cutIndex h (X v) (I v)) :=
  addressD (depthD k) (insertD (RV.const _) z)

theorem startCutD (a : GridDef H) (y : RV A Y) (h : Real M)
    (n : Num A I) (p : Num A J) (k : Num A K) (z : RV A X) :
    D A (fun v => startCut H (Y v) h (I v) (J v) (K v) (X v)) :=
  (powerD (depthD k)).lt (stretchD ((a n y (depthD k)).call (cutIndexD h z k)) p)

theorem diffCutD (a : GridDef H) (d : Num A L) (h : Real M)
    (n : Num A I) (p : Num A J) (k : Num A K) (z : RV A X) :
    D A (fun v => diffCut H (L v) h (I v) (J v) (K v) (X v)) :=
  (stretchD (powerD (depthD k)) (((FnV.fixed (strong_clock a).inside).call d).hi.lo)).lt
    (stretchD (weightD a d n.s (depthD k) (cutIndexD h z k)) p)

theorem startCut_price (ad : AD M) (a : GridDef H) (v : Low H y h (plus p (S j)) n) :
    Thin (fun z => Later fun k => startCut H y h n p k z) j := by
  apply liminf_price ad (F:=startCut H y h n p)
    (fun k z => startCutD a (RV.const _) _ (Num.const _) (Num.const _) k z)
  intro r
  obtain ⟨k,u,l⟩ := v r
  let q := depth k
  let f := fiberWeights k h (H n y q)
  have e : stretch (accum f (pow q)) (plus p (S j)) ≤ stretch (pow q) q := by
    apply ll (stretch_mono _ (fiber_count (coord_in a n y q) k h))
    rw [stretch_swap]
    apply ll (stretch_mono k l)
    rw [scaled_pow,units_vertex]
    exact refl _
  refine ⟨k,u,(markov (fiber_in (coord_in a n y q) k h) e).sub ?_⟩
  intro z t
  rw [Over,fiberWeights,lift_address]
  exact t

theorem diffCut_price (ad : AD M) (a : GridDef H) (v : Controlled H d h)
    (e : plus p (S j) ≤ d) (n : N M) :
    Thin (fun z => Later fun k => diffCut H d h n p k z) j := by
  apply liminf_price ad (F:=diffCut H d h n p)
    (fun k z => diffCutD a (Num.const _) _ (Num.const _) (Num.const _) k z)
  intro r
  obtain ⟨k,u,l⟩ := controlled_l1 a v (S n) r
  refine ⟨k,u,(markov (fiber_in (weights_in a d (S n) (depth k)) k h)
    (ll (scale_order _ e) l)).sub ?_⟩
  intro z t
  rw [Over,fiberWeights,lift_address,pow,stretch_assoc]
  exact t

end MartinLR.Recovery.Hidden
