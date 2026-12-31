import MartinLR.Transfer.LocalGate
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1700000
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

def band (k c q p β r : N M) :=
  Used J k c q p r ∧ Cut.below C.K (cutOf c) r ∧ ¬Cut.below C.K β r

def partMask (k c q p β j : N M) := band J k c q p β (lo j)

theorem bandsD (k c q p β : N M) : LocalPred M (band J k c q p β) :=
  fun r => ((usedPC J (kon k) (kon c) (kon q) (kon p) ident).localPred r).and
    ((Cut.belowD (RV.const _) (Num.const _) r).and
      (Cut.belowD (RV.const _) (Num.const _) r).neg)

theorem partD (k c q p β : N M) : LocalPred M (partMask J k c q p β) :=
  fun r => bandsD J k c q p β r.lo

theorem band_above (d : band J k c q p β r) (b : Cut.below C.K β j) :
    Hyp.Lt C.K j r := by
  rcases Cut.linear C.order j r with e|e|e
  · exact (d.2.2 (e ▸ b)).elim
  · exact e
  exact (d.2.2 (Cut.down C.order e b)).elim

theorem see_fill (k c q p β : N M) (T U : Real M) :
    Sees J k c q p (fill (Cut.mask C.K β) T U) (fill (partMask J k c q p β) U T) := by
  intro j h d
  rw [fill_bit (Cut.maskD _ _),fill_bit (partD J _ _ _ _ _)]
  by_cases g : Cut.mask C.K β j
  · rw [ite_eq_left g,ite_eq_right (fun h => h.2.2 g)]
  rw [ite_eq_right g,ite_eq_left (show partMask J k c q p β j from ⟨h,d,g⟩)]

def startTrial (c q l z s i : N M) := indexAt c q l z (S (Spacing.endAt s i))
def endTrial (c q l z s i : N M) := finishAt c q l z (Spacing.endAt s (S i))
def trialCut (C : Course M) (a : Fn M) (c q l z s i : N M) :=
  S (upper C c (a (startTrial c q l z s i)))
def trialMask (a : Fn M) (k c q l z s i : N M) :=
  partMask J k c q (endTrial c q l z s i) (trialCut C a c q l z s i)

theorem trial_nonzero (d : Usable J k c (lo x) l z) (p : Branches J k c x t a)
    (lim : Cut.Limit C.K (cutOf c)) (b : Spaced s n (Chunks.offset c (lo x))) (g : i<n)
    (m : trialMask J a k c (lo x) l z s i r) : lo r≠0 := by
  intro e
  exact m.2.2 (below_first J p lim (active_index J d _) (index_positive b g) (.inl e) m.2.1)

theorem ordered_slots (b : Spaced s n (Chunks.offset c q)) (e : i<j) (d : j<n) :
    endTrial c q l z s i ≤ startTrial c q l z s j := by
  have r : S (Spacing.endAt s j) ≤ fan c q := by
    rw [Chunks.arity]
    have g := tll (b.strict j) (b.mid_le (Sle.mpr d))
    simp only [←Counting.mul_eq,Limit.mul_bridge] at g
    exact le_of_lt g
  have g : 0<Spacing.endAt s (S i) := tll (pow_pos _) (ll (leP _ _) (b.base _))
  have h : Spacing.endAt s (S i) ≤ Spacing.endAt s j := by
    simp only [Spacing.endAt,←Counting.mul_eq,Limit.mul_bridge]
    exact monoR _ (mul_rle (Sle.mpr e) _)
  exact mul_rle (Sle.mpr (strictR _ (slot_strict g (ltS.mpr h) r))) _

include eq

theorem ordered_trials (d : Usable J k c (lo x) l z) (p : Branches J k c x t a)
    (lim : Cut.Limit C.K (cutOf c)) (b : Spaced s n (Chunks.offset c (lo x))) (e : i<j) (h : j<n)
    (m : trialMask J a k c (lo x) l z s i r) (m' : trialMask J a k c (lo x) l z s j u) :
    Hyp.Lt C.K (lo r) (lo u) :=
  band_above J m' (previous_below J eq p lim (active_index J d _) (index_positive b h)
    (Used.up J (ordered_slots b e h) m.1) m.2.1)

theorem run_eq (lim : Cut.Limit C.K (cutOf c)) (p : Inside a)
    (k q l z s i u : N M) (T : Real M) (r : N M) :
    let O := J.observer B v v' y'
    runAt J O a k c q l z s i u T r =
      output J O a k c q l z s i u (fill (trialMask J a k c q l z s i)
        (Energy.point (coins J O k) r) T) :=
  output_same J v v' y' eq (see_fill J _ _ _ _ _ T _) lim p u

def onBlock (a : Fn M) (k c q l z s i u : N M) (T : Real M) (r : N M) :=
  output J O a k c q l z s i u (fill (trialMask J a k c q l z s i) (Energy.point (coins J O k) r) T)

theorem block_price (v₀ : AtCall J k c x t) (lim : Cut.Limit C.K (cutOf c))
    (d : Usable J k c (lo x) l z) (s i u j : N M) (T : Real M) :
    let O := J.observer B v v' y'
    16*tally (fun r => onBlock J O (branch J k c x t) k c (lo x) l z s i u T r = S j)
      (Q J O k) ≤ Q J O k := by
  intro O
  have h := branchPC J (kon k) (kon c) (kon x) (kon t) ident
  have r := price J O lim d (branch_ok J v₀ lim) h s i u j T
  have e : runAt J O (branch J k c x t) k c (lo x) l z s i u T=
      onBlock J O (branch J k c x t) k c (lo x) l z s i u T :=
    funext (run_eq J v v' y' eq lim h.1 _ _ _ _ _ _ _ T)
  rwa [e] at r

end Book
end Visits
end MartinLR.Transfer

