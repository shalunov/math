import MartinLR.Transfer.FairDraw
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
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

theorem price_reduce (p : Grid.Plan M) {v u : N M} (b : pow (6*p.s)*v≤2*u) :
    pow p.id*v≤u := by
  have a : S p.id≤6*p.s := Grid.slack (5*p.id+6*p.r+6*p.h+59) (by
    rw [succ_add]; unfold Grid.Plan.s; grind)
  have z := ll (mul_rle (Grid.mpow a) v) b
  rw [Grid.twoS,show 2*pow p.id*v=2*(pow p.id*v) by grind] at z
  exact dropL (show (0:N M)<2 from ltS.mpr (zle _)) z

theorem spoil_price (H : Catalogue w) (u : TLe (join w X) Y) (a' : TLe A₀ Y)
    (y : C.o=IU823FO.bit Y) (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c))
    (h : Inside a) :
    Thin (Spoil J (J.observer H u a' y) h k c (lo x)) (lo x) := by
  let O := J.observer H u a' y
  apply fair_draw J O h k c _ (after_observations J O y v)
  intro T
  obtain ⟨p,s⟩ := Limit.cost (valid_table J H u a' y v l h T) (pow_pos _) (pow_pos _)
  refine ⟨p,?_⟩
  unfold width blocks
  rw [node_id J v,←Grid.Plan.sample_bits]
  exact price_reduce (plan c (lo x)) s

end Visits
end MartinLR.Transfer
