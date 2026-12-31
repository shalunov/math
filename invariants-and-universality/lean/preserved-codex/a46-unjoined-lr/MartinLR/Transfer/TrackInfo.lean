import MartinLR.Transfer.JointFree
import MartinLR.Transfer.TrialTail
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

structure Known (a : Fn M) (k c q l z s i : N M) (T T' : Real M) : Prop where
  start : ∀ r, track J O k c q l z s r T i=track J O k c q l z s r T' i
  rank : ∀ r, pick J O k c q l z s i r T=pick J O k c q l z s i r T'
  rule : ∀ u, function J O a k c q l z s i u T=function J O a k c q l z s i u T'

theorem Known.trans {J : Journal C (join w X) e} {O : Observations Y}
    (f : Known J O a k c q l z s i T T') (g : Known J O a k c q l z s i T' U) :
    Known J O a k c q l z s i T U :=
  ⟨fun r => (f.start r).trans (g.start r),fun r => (f.rank r).trans (g.rank r),
    fun u => (f.rule u).trans (g.rule u)⟩

theorem info_local (p : Inside a) (h : Agree T T' (span J O.width k)) (c q l z s i : N M) :
    Known J O a k c q l z s i T T' := by
  constructor
  · intro r
    unfold track pick nextAt Chunks.names Chunks.valid
    rw [P_eq J O h]
  · intro r
    unfold pick Chunks.names Chunks.valid
    rw [P_eq J O h]
  intro u
  funext r
  apply output_local J O p
  intro j v
  have d : LocalPred M (slice J a k c q l z s i) := sliceD J a k c q l z s i
  rw [Register.put,Register.put,Register.write_bit _ d,Register.write_bit _ d,h _ v]

def Saved (a : Fn M) (k c q l z s i : N M) (T T' : Real M) :=
  ∀ r, r<span J O.width k → Used J k c q (endTrial c q l z s i) (lo r) →
    Cut.below C.K (trialCut C a c q l z s i) (lo r) → IU823FO.bit T r=IU823FO.bit T' r

include eq

theorem saved_info (d : Usable J k c (lo x) l z) (p : Branches J k c x t a) (u : Inside a)
    (lim : Cut.Limit C.K (cutOf c)) (b : Spaced s n (Chunks.offset c (lo x))) (g : i<n)
    (h : Saved J (J.observer B v v' y') a k c (lo x) l z s i T T') :
    Known J (J.observer B v v' y') a k c (lo x) l z s i T T' := by
  let O := J.observer B v v' y'
  let V := fun r => r<span J O.width k
  have m : LocalPred M V := fun r => r.lt (Num.const _)
  let R := fill V T' T
  have y : Agree R T' (span J O.width k) := by
    intro r h
    rw [fill_bit m,ite_eq_left (show V r from h)]
  have f : PriorBits J a k c (lo x) l z s i T R := by
    intro r j w
    rw [fill_bit m]
    split
    next e => exact h _ e j w
    rfl
  exact Known.trans ⟨fun r => track_same J v v' y' eq b g (prior_see J eq d p lim b g f) r _ (refl _),
    pick_same J v v' y' eq d p lim b g f,frozen J v v' y' eq lim u f⟩ (info_local J O u y _ _ _ _ _ _)

theorem saved_prior (d : Usable J k c (lo x) l z) (p : Branches J k c x t a)
    (lim : Cut.Limit C.K (cutOf c)) (b : Spaced s n (Chunks.offset c (lo x))) (g : j<n) (e : i≤j)
    (h : Saved J O a k c (lo x) l z s j T T') :
    Saved J O a k c (lo x) l z s i T T' := by
  rcases e with rfl|e
  · exact h
  intro r v w a'
  have a := Cut.down C.order (Cut.before.mp a') (picked lim _).2.1
  have q := Used.up J (ordered_slots b e g) w
  exact h _ v (Used.up J (start_before b j) q)
    (previous_below J eq p lim (active_index J d _) (index_positive b g) q a)

end Book
end Visits
end MartinLR.Transfer
