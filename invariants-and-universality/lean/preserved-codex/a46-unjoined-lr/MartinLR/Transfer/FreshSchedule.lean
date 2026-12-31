import MartinLR.Transfer.TicketOrder

/-! All support read by a processed action is recorded at release.
The next distinct processed interval therefore has fresh active
arrays. Each fixed row has its final copy deadline at its own root. -/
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



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}

def issue (T : Real M) (k c x t j l z i u : N M) :=
  action J O k c x t l z (Allocation.phase J O T (lo x) j) i
    (sampleRank c (lo x) (rankStart J O (lo x) j) i T) u

theorem phase_space (v : Ticket J O T k c x t j l z) :
    Spaced (Allocation.phase J O T (lo x) j) (Schedule.lanes (plan c (lo x)).s)
      (Chunks.offset c (lo x)) := by
  rw [Allocation.phase,Allocation.scale,node_id J v.visit]
  exact Allocation.spaced _ _ _

theorem opening_le (v : Ticket J O T k c x t j l z) (p : N M) :
    marker J k c x t l z ≤ lo (branch J k c x t (indexAt c (lo x) l z p)) := by
  rcases first_index c (lo x) l z p with b|b
  · exact .inl (by rw [marker,b])
  exact .inr (Guard.reverse_siblings J v.visit (branch_ok J v.visit v.lim)
    (active_index J v.ready _) (active_index J v.ready _) b)

theorem touched_or_past (v : Ticket J O T k c x t j l z)
    (h : (issue J O T k c x t j l z i u).touched r ∨ (issue J O T k c x t j l z i u).past r) :
    Used J k c (lo x) (endTrial c (lo x) l z (Allocation.phase J O T (lo x) j) i) r ∧
      Cut.below C.K (cutOf c) r := by
  rcases h with ⟨⟨h,b,_⟩,_⟩ | ⟨h,d⟩
  · exact ⟨h,b⟩
  exact ⟨h,Cut.down C.order (Cut.before.mp d) (picked v.lim _).2.1⟩

theorem outside (v : Ticket J O T k c x t j l z)
    (g : i<Schedule.lanes (plan c (lo x)).s)
    (h : (issue J O T k c x t j l z i u).touched r) :
    ¬Walk.recorded r (branch J k c x t
      (startTrial c (lo x) l z (Allocation.phase J O T (lo x) j) i)) :=
  fun b => h.1.2.2 (below_first J (branch_ok J v.visit v.lim) v.lim
    (active_index J v.ready _) (index_positive (phase_space J O v) g) (.inr b) h.1.2.1)

theorem deadline (v : Ticket J O T k c x t j l z)
    (h : (issue J O T k c x t j l z i u).touched r) : k≤r := by
  apply (total _ _).resolve_right
  intro b
  let s := Allocation.phase J O T (lo x) j
  let m := startTrial c (lo x) l z s i
  have y := (branch_ok J v.visit v.lim m (active_index J v.ready _)).2
  obtain ⟨w,_,d⟩ := picked v.lim (branch J k c x t m)
  exact h.1.2.2 (Fresh.prior C.order w d (.inr (reserved_root J y b)) h.1.2.1)

include eq

theorem within (v₀ : Ticket J O T k c x t j l z) (e : i<i')
    (g : i'<Schedule.lanes (plan c (lo x)).s) (u u' : N M) :
    Register.Move.Fresh (issue J O T k c x t j l z i u) (issue J O T k c x t j l z i' u') := by
  intro r w
  apply not_or.mp
  intro b
  have m := (touched_or_past J O v₀ b).1
  exact outside J O v₀ g w (all_earlier J eq (branch_ok J v₀.visit v₀.lim)
    (active_index J v₀.ready _) (Used.up J (ordered_slots (phase_space J O v₀) e g) m))

theorem between (v₀ : Ticket J O T k c x t j l z)
    (v₁ : Ticket J O T k' c' x' t' j' l' z')
    (a : marker J k c x t l z<marker J k' c' x' t' l' z')
    (g : i<Schedule.lanes (plan c (lo x)).s) (g' : i'<Schedule.lanes (plan c' (lo x')).s)
    (u u' : N M) :
    Register.Move.Fresh (issue J O T k c x t j l z i u) (issue J O T k' c' x' t' j' l' z' i' u') := by
  intro r w
  apply not_or.mp
  intro b
  have m := (touched_or_past J O v₀ b).1
  have y := all_earlier J eq (branch_ok J v₀.visit v₀.lim) (active_index J v₀.ready _)
    (Used.up J (before_close (phase_space J O v₀) g) m)
  have l := (branch_ok J v₀.visit v₀.lim _ (active_index J v₀.ready (fan c (lo x)))).2
  let s := Allocation.phase J O T (lo x') j'
  let p := S (Spacing.endAt s i')
  have h := (branch_ok J v₁.visit v₁.lim _ (active_index J v₁.ready p)).2
  have q := ll (no_interleave J O v₀ v₁ a) (opening_le J O v₁ p)
  exact outside J O v₁ g' w ((irreversible J l h q r).2 y)

end Book
end Visits
end MartinLR.Transfer
