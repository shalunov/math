import MartinLR.Recovery.FiberLarge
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

open Consumer Chart
open FirstJump.Majorants.Internal (Converges quoteD limitD)
open FirstJump.Majorants.Internal.L2 (Band band_side approx approxW Graph grid)
variable {T : Real M → Fn M} {row : Fn M}

variable {Q₁ : Γ → N M}

open FirstJump.Majorants.Internal (Event Family Fiber fiber_mass fiberL fiberR trialD
  trial_mono event_iff)
variable {E β₀ Z₀ : Real M} {lev₀ : Fn M}

theorem window_markov (t : Measured φ) (w : Window l φ)
    (u : stretch (fairSum l φ) (plus p j) ≤ stretch (pow q) l) :
    Thin (fun z => pow q < stretch (φ z) p) j := by
  rw [scaled_pow] at u
  apply (markov (n:=l) (B:=q) (d:=p) (k:=j) (measured_in (fair l) t) u).sub
  intro z b
  unfold Over
  have e : Agree (point (fair l) (address l z)) z l :=
    addr_agree (address_point (addr_lt l z))
  change pow q < stretch (φ (point (fair l) (address l z))) p
  rwa [w _ _ e]

def Denial (H : N M → Real M → N M → Fn M) (d n p : N M) (x r h z : Real M)
    (k : N M) (t : Real M) :=
  pow (depth k) < stretch (actual H d n (depth k) (cutIndex h z k) x r t) p

theorem denialD (a : GridDef H) (d n p : N M) (x r h z : Real M) :
    ChoiceDef M (Denial H d n p x r h z) :=
  fun k t => (powerD (depthD k)).lt (stretchD ((a (Num.const n)
    (vdD (FnV.fixed (strong_clock a).inside) (Num.const d)
      (RV.const x) ((RV.const r).join t)) (depthD k)).call
    (cutIndexD h (RV.const z) k)) (Num.const p))

theorem denial_price (ad : AD M) (a : GridDef H)
    (v : SmallMeans H d n (plus p (S j)) h z) (x r : Real M) (i : N M) :
    Thin (fun t => Later fun k => Denial H (plus d (ev i)) n p x r h z k t) j := by
  apply liminf_price ad (denialD a _ _ _ x r h z)
  intro b
  obtain ⟨m,e⟩ := v i x r
  let k := plus m b
  let l := plus d (ev i)
  exact ⟨k,leQ ..,window_markov (actualM a l n (depth k) (cutIndex h z k) x r)
    (actualW a l n (depth k) (cutIndex h z k) x r) (e k (leP ..))⟩

theorem section_price (ad : AD M) (a : GridTables T row)
    {β : Real M → Real M} (v : ∀ y, Family E lev₀ (β y) (T y))
    (u : SmallMeans (grid T row) d n (plus (S p) (S j)) h z) (x r : Real M) (i : N M) :
    Thin (fun t =>
      let y := vd (strong (grid T row)) (plus d (ev i)) x (join r t)
      ¬Thin (Event E (β y) (Chart.record (T y)) (row n) (insert h z)) p) j := by
  apply (denial_price ad a.terms u x r i).sub
  intro t b
  apply (event_large (v _) b).map
  intro k g
  unfold Denial actual cutIndex
  rw [grid_value]
  exact g

end MartinLR.Recovery.Hidden
