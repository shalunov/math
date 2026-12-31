import MartinLR.Recovery.CommonObservation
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

theorem fiber_upper (a : Family E lev₀ β₀ f) (i : N M) (x : Real M) (b : n ≤ q) :
    stretch (size (FirstJump.Majorants.Internal.Fiber E β₀ (Chart.record f) i n x) n) q ≤
      stretch (S (approx f i q q x)) n := by
  have g := fiber_mass E β₀ (Chart.record f) i x b
  have t := a.dominates i x q (ev q) (refl _) q
  apply cancel_stretch (n:=ev q)
  rw [stretch_swap,stretch_swap _ n]
  apply ll (stretch_mono _ g)
  rw [stretch_swap]
  apply ll (stretch_mono _ t)
  exact stretch_mono _ (stretch_mono _ (a.valid.narrow _ _))

theorem fiber_small (a : Family E lev₀ β₀ f) (e : n ≤ q) (u : S p ≤ q)
    (t : stretch (approx f i q q x) (S p) ≤ pow q) :
    Thin (FirstJump.Majorants.Internal.Fiber E β₀ (Chart.record f) i n x) p := by
  apply clopen_thin (fiberR _ _ _ _ _ _) (fiberL _ _ _ _ _ _)
  apply cancel_stretch (n:=q)
  rw [stretch_swap]
  apply ll (stretch_mono _ (fiber_upper a i x e))
  rw [stretch_swap,scaled_pow n q,Cubical.as_succ]
  exact stretch_mono _ (half_add t (Radius.pow_mono u))

theorem event_large (a : Family E lev₀ β₀ f)
    (t : ¬Thin (Event E β₀ (Chart.record f) i x) p) :
    Later fun k => pow (depth k) < stretch (approx f i (depth k) (depth k) x) (S p) := by
  apply Classical.byContradiction
  intro b
  let F := fun n => FirstJump.Majorants.Internal.Fiber E β₀ (Chart.record f) i n x
  have g : ChoiceDef M F := fun n z =>
    trialD E (RV.const _) (RV.const _) (Num.const _) n ((RV.const x).join z)
  have r : nested F := fun e y v => trial_mono e (fun _ _ => id) _ v
  have l (n) : Thin (F n) p := by
    obtain ⟨k,u,h⟩ := find_small b (plus n (S p))
    have w := ll u (before_depth _)
    exact fiber_small a (ll (leP ..) w) (ll (leQ ..) w) ((total _ _).resolve_right h)
  exact t ((union_price g r (fun _ => (fiberL _ _ _ _ _ _).overt) l).sub (fun _ => (event_iff ..).mp))

end MartinLR.Recovery.Hidden
