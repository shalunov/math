import MartinLR.Transfer.MeshRecord
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 250000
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


def pick (k c q l z s i r : N M) (T : Real M) :=
  if Chunks.valid J O k c q l z T (midAt s i) r then
    Spacing.parent (L J O k c q l z) (names J O k c q l z T (midAt s i) r) (midAt s i) else 0

theorem mid_prior (b : Spaced s n (Chunks.offset c q)) (e : i<n) :
    finishAt c q l z (midAt s i) ≤ startTrial c q l z s i := by
  have u : 0<midAt s i := by
    have y := b.base i
    rw [←b.mid i] at y
    have z := pow_pos (lo s)
    apply (total _ _).resolve_left
    intro h
    rw [show midAt s i=0 from anti h (zle _),show (0:N M)+radius s=radius s by grind] at y
    have w := strictR (radius s) z
    rw [p0] at w
    exact nlt y w
  have y : midAt s i<S (Spacing.endAt s i) :=
    ltS.mpr (ll (leP _ _) (.inl (b.mid i)))
  have v : S (Spacing.endAt s i) ≤ fan c q := by
    rw [Chunks.arity]
    have h := b.strict i
    have t := tll h (b.mid_le (Sle.mpr e))
    simp only [←Counting.mul_eq,Limit.mul_bridge] at t
    exact le_of_lt t
  exact mul_rle (Sle.mpr (strictR _ (slot_strict u y v))) _

theorem start_before (b : Spaced s n (Chunks.offset c q)) (i : N M) :
    startTrial c q l z s i ≤ endTrial c q l z s i :=
  mul_rle (ll (monoR _ (slot_mono _ (le_of_lt
    (tll (b.strict i) (ll (leP _ _) (.inl (b.mid _))))))) (le_of_lt (IU823FO.next _))) _

include eq

theorem prior_see (d : Usable J k c (lo x) l z) (p : Branches J k c x t a)
    (lim : Cut.Limit C.K (cutOf c)) (b : Spaced s n (Chunks.offset c (lo x))) (g : i<n)
    (e : PriorBits J a k c (lo x) l z s i T T') :
    Sees J k c (lo x) (startTrial c (lo x) l z s i) T T' := by
  intro r y u
  exact e r (Used.up J (start_before b i) y)
    (previous_below J eq p lim (active_index J d _) (index_positive b g) y u)

theorem pick_same (d : Usable J k c (lo x) l z) (p : Branches J k c x t a)
    (lim : Cut.Limit C.K (cutOf c)) (b : Spaced s n (Chunks.offset c (lo x))) (g : i<n)
    (e : PriorBits J a k c (lo x) l z s i T T') (r : N M) :
    let O := J.observer B v v' y'
    pick J O k c (lo x) l z s i r T=pick J O k c (lo x) l z s i r T' := by
  intro O
  have h := Sees.down J (mid_prior b g) (prior_see J eq d p lim b g e)
  unfold pick
  simp only [O,names_same J v v' y' eq h (refl _),valid_same J v v' y' eq h (refl _)]

end Book
end Visits
end MartinLR.Transfer
