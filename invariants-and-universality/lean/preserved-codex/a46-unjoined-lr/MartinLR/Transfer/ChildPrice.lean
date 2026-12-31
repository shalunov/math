import MartinLR.Transfer.LeafPacking
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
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

def plan (c i : N M) := childPlan i (Walk.exponent c) (Walk.height c)
def R (k c i : N M) := Schedule.Clock.units (J.resolution k) (Flow.level c i)
def Q (k : N M) := pow (span J O.width k)

theorem amount_part (v : AtCall J k c x t) (u : Cut.Limit C.K (cutOf c)) (j : N M) :
    sigma (J.last k) (portion J k c (lo x) j) ≤ R J k c (lo x) := by
  have a := packed_size J (k:=k) (c:=branchAt C c (lo x) j 0)
    (by rw [branchDepth]; exact level_small J v u)
  rw [size,branchDepth] at a
  exact a

theorem parent_size (v : AtCall J k c x t) (u : Cut.Limit C.K (cutOf c)) :
    size J k c=(plan c (lo x)).layout.size*R J k c (lo x) := by
  have h := level_small J v u
  have d := Schedule.Clock.units_eq (ll (leP _ _) h)
  have t := Schedule.Clock.units_eq h
  rw [Flow.level,powPlus] at t
  rw [Plan.grid_size]
  change Schedule.Clock.units (J.resolution k) (dep c) =
    pow (Flow.block c (lo x)) * Schedule.Clock.units (J.resolution k) (Flow.level c (lo x))
  have m := d.trans t.symm
  rw [show ∀ a b r : N M, a*b*r=a*(b*r) by intros; grind] at m
  exact anti (dropL (pow_pos _) (.inl m)) (dropL (pow_pos _) (.inl m.symm))

theorem inverse (c i : N M) :
    (plan c i).inverse = 16 * pow (Walk.exponent c) := by
  change pow (Walk.exponent c+4)=_
  rw [powPlus,show pow (4:N M)=16 by change pow (S (3:N M))=_; rw [twoS,pow3]; grind]
  grind

theorem threshold_child (C : Course M) (c i j z : N M) :
    pow (Walk.exponent (branchAt C c i j z))=16*(plan c i).inverse := by
  have a : Walk.exponent (branchAt C c i j z)=Walk.exponent c + 8 := by
    simp only [branchAt,Walk.part,frame,Walk.exponent,Walk.node,lo_cp,hi_cp]
  rw [a,show Walk.exponent c + 8=(Walk.exponent c + 4)+4 by grind,
    powPlus,show pow (4:N M)=16 by change pow (S (3:N M))=_; rw [twoS,pow3]; grind]
  exact times_comm _ _

theorem child_price (k c i j z : N M) :
    price J O k (branchAt C c i j z)=R J k c i*Q J O k := by
  rw [price,size,branchDepth]
  exact times_comm _ _

theorem lost (v : AtCall J k c x t) (u : Cut.Limit C.K (cutOf c)) (f : Fails J O D T k c) :
    16*((plan c (lo x)).layout.size * (R J k c (lo x)*Q J O k)) <
    (plan c (lo x)).inverse*sigma (plan c (lo x)).layout.size (component J O D T k c (lo x)) := by
  have b : (plan c (lo x)).layout.size=pow (Flow.block c (lo x)) := Plan.grid_size _
  rw [inverse,b,sum_component J O v u]
  rw [Fails,price,parent_size J v u,b] at f
  unfold Q
  exact (show ∀ a b c r w : N M, a*(b*c)<r*w → 16*(b*(c*a))<16*r*w from by
    intro a b c r w h
    rw [show b*(c*a)=a*(b*c) by grind,show 16*r*w=16*(r*w) by grind]
    exact mul_llt (ltS.mpr (zle _)) h) _ _ _ _ _ f

end Visits
end MartinLR.Transfer
