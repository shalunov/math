import MartinLR.Recovery.StartingCut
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

def HighPair (H : N M → Real M → N M → Fn M) (d : N M) (h : Real M)
    (n p i : N M) (z : Real M) :=
  (Later fun k => diffCut H (plus d (ev i)) h n (plus p i) k z) ∨
  (Later fun k => diffCut H (plus d (S (ev i))) h n (plus p i) k z)

def HighTail (H : N M → Real M → N M → Fn M) (d : N M) (h : Real M)
    (n p : N M) (z : Real M) := ∃ i, HighPair H d h n p i z

theorem diff_laterD (a : GridDef H) (d : Num A I) (h : Real M) (n : N M)
    (p : Num A J) (z : RV A X) :
    D A (fun v => Later fun k => diffCut H (I v) h n (J v) k (X v)) := by
  apply D.exN
  apply D.allN
  let k := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.le k).imp
    (diffCutD a d.up.up h (Num.const _) p.up.up k z.up.up)

theorem highPairD (a : GridDef H) (d : N M) (h : Real M) (n p : N M) :
    ChoiceDef M (HighPair H d h n p) :=
  fun i z => (diff_laterD a ((Num.const d).add (i.add i)) h n ((Num.const p).add i) z).or
    (diff_laterD a ((Num.const d).add (i.add i).s) h n ((Num.const p).add i) z)

theorem pair_alloc (t : plus p (S (S (S j))) ≤ d) (i : N M) :
    plus (plus p i) (S (S (plus j (S i)))) ≤ plus d (ev i) := by
  apply ll _ (monoL (ev i) t)
  rw [ps j i,←sp j i,←sp (S j) i,←sp (S (S j)) i,add_assoc p i,←add_assoc i,comm i (S (S (S j))),add_assoc,
    ←add_assoc]
  exact refl _

theorem highTail_price (ad : AD M) (a : GridDef H) (n : N M)
    (u : ∀ m, d ≤ m → Controlled H m h) (t : plus p (S (S (S j))) ≤ d) :
    Thin (HighTail H d h n p) j := by
  apply thin_sum ad (highPairD a d h n p)
  intro i
  have b := pair_alloc t i
  exact (diffCut_price ad a (u _ (leP ..)) b n).either
    (diffCut_price ad a (u _ (leP ..)) (ll b (monoR _ (le_of_lt (next _)))) n)

end MartinLR.Recovery.Hidden
