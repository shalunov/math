import MartinLR.Transfer.GroupData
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

variable {β n w' : N M}

variable {P : N M → Prop}
theorem vacant (l : j<pow (Flow.block c q))
    (v : ¬live C.Z (dep c) (Walk.addr c) (Flow.block c q) j)
    (D T : Real M) (k β : N M) : resampled J O D T k c q j β=0 := by
  refine Eq.trans (sigma_eq (termIn J O _ _ _ _ _ _ _) (inside_const (0:N M)) ?_) ?_
  · intro i p
    rw [empty_part J l v p]
    grind
  rw [sum_const]
  grind

theorem failed_live (l : j<(plan c q).layout.size)
    (v : Fails J O D T k (branchAt C c q j (a j))) : live C.Z (dep c) (Walk.addr c) (Flow.block c q) j := by
  rw [erased_iff,ownMass] at v
  rw [Plan.grid_size] at l
  apply Classical.byContradiction
  intro n
  rw [vacant J O l n,show 16*(plan c q).inverse*0=0 by grind] at v
  exact lt0 _ v

theorem good (v : AtLimit J O P D T k c x t)
    (h : Inside a) (b : Branches J k c x t a)
    (valid : (data J O h T k c (lo x)).Valid (plan c (lo x)).layout (plan c (lo x)).H
      (R J k c (lo x)) (Q J O k))
    (draw : Lottery.Box (plan c (lo x)).trials (plan c (lo x)).layout.atoms w')
    (used : ∀ j, P (cp (lo x) j) →
      (plan c (lo x)).layout.Occupied (plan c (lo x)).trials w' j)
    (clean : ¬Limit.Error (plan c (lo x)) (data J O h T k c (lo x)) (R J k c (lo x)) (Q J O k) w') :
    ∃ j l z, Limit.Good (plan c (lo x)) (data J O h T k c (lo x)) (R J k c (lo x))
      (Q J O k) w' D j l z := by
  obtain ⟨u,_,e,f,g⟩ := v
  have bound (i) (_ : i<(plan c (lo x)).layout.size) :
      component J O D T k c (lo x) i ≤ R J k c (lo x)*Q J O k := by
    rw [component,resampled_eq]
    exact cap_sum J O u e _ _ _ _
  rcases Limit.at_draw valid (pow_pos _) (pow_pos _) draw clean (fullIn J O D T k c (lo x))
    (failedIn J O h D T k c (lo x)) bound (keep_eq J O h D T k c (lo x)) (lost J O u e f)
    with ⟨i,p,d,n⟩|r
  · have live := failed_live J O p d
    obtain ⟨_,_,_,_,w⟩ := g i live
    exact (w (a i) (b i live).1 (b i live).2 (fun q => n (used _ q)) d).elim
  exact r

end Visits
end MartinLR.Transfer
