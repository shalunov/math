import MartinLR.Transfer.CurrentExposure
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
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

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)

open CDF.Kernel

variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}

variable {G : Coins y₀}

include eq

theorem exposed (d : Usable J k c (lo x) l z) (f : AtCall J k c x t)
    (lim : Cut.Limit C.K (cutOf c)) (b : Spaced s n (Chunks.offset c (lo x))) (g : i<n)
    (u : Ample J (J.observer B v v' y') k c (lo x) p n m G.width)
    (X₀ : Real M) (r y : N M) (sign : Prop) :
    let O := J.observer B v v' y'
    let q := lo x
    let a := branch J k c x t
    Mesh.Trial.Exposed (fun j => traceAt J O a k c q l z s p i m G j=y)
      y₀ (Chunks.rows c q) (Rates.invDelta (plan c q).s)
      (event J O a k c q l z s p r i m sign G X₀) := by
  intro O q a
  let U := sourceAt p G X₀ y
  let F := track J O k c q l z s r U i
  let h := sizeAt J O a k c q l z s i
  let L := span J O.width k
  let A := slice J a k c q l z s i
  let W := Register.overwrite C.K A L (L+m) (digitAt c q p i) (widthAt c q) G
  have w := branch_ok J f lim
  have j := trace_iff J v v' y' eq d w (branchIn J _ _ _ _) lim b g u X₀ r
  by_cases e : Eligible J O k c q l z s r i U
  · have z₀ : ¬A 0 := fun l => without_zero J d w lim b g l rfl
    have h₀ := Register.joint_free C.order (sliceD J a k c q l z s i) z₀
      u.array (ample_ranks u.ranks g) y (c:=G)
    rw [rank_size] at h₀
    refine .inr ⟨h,L,m,function J O a k c q l z s i F U,
      choice J O a k c q l z s i F U,sign,minim (Matching J O k c q l z s r i U),
      readingAt J O a k c q l z s p i m G,W,
      functionIn J O (branchIn J _ _ _ _) _ _ _ _ _ _ _ _ _,
      valid_choice J v v' y' eq f lim d s i F U,
      (min_spec (matchingD J O k c q l z s r i U) e.2).1.1,h₀,?_⟩
    intro y' _ a'
    have h := j y' sign
    change traceAt J O a k c q l z s p i m G y'=y at a'
    dsimp only at h
    rw [a'] at h
    exact h.trans (or_iff_right (fun g => g e))
  refine .inl ?_
  intro y' _ a'
  apply (j y' sign).mpr
  left
  rw [a'];exact e

theorem experiment (d : Usable J k c (lo x) l z) (f : AtCall J k c x t)
    (lim : Cut.Limit C.K (cutOf c))
    (b : Spaced s (Schedule.lanes (plan c (lo x)).s) (Chunks.offset c (lo x)))
    (u : Ample J (J.observer B v v' y') k c (lo x) p (Schedule.lanes (plan c (lo x)).s) m G.width)
    (X₀ : Real M) (r : N M) (sign : N M → Prop) :
    let O := J.observer B v v' y'
    let q := lo x
    let a := branch J k c x t
    let W := fun i => event J O a k c q l z s p r i m (sign i) G X₀
    SeqDef M W → Mesh.Trial.Experiment W (plan c q).s y₀ := by
  intro O q a W D i w
  have g : i<Schedule.lanes (plan c q).s := by rw [trial_size];exact w
  refine ⟨traceAt J O a k c q l z s p i m G,W,traceIn J O _ _ _ _ _ _ _ _ _ _ _,D,?_,
    fun y => exposed J v v' y' eq d f lim b g u X₀ r y (sign i)⟩
  intro y _ j e
  exact prior_award J v v' y' eq d (branch_ok J f lim) (branchIn J _ _ _ _) lim b g e u
    (trace_off J O a k c q l z s p i m G y) X₀ r (sign j)

end Book
end Visits
end MartinLR.Transfer
