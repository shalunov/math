import MartinLR.Transfer.ChildGate
import MartinLR.Transfer.LateInterval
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

def Usable (k c q l z : N M) :=
  let B := (plan c q).layout
  l<B.depth ∧ z<B.count (S l) ∧ ∀ i, i<B.fan → Begun J k c q (chunk c q l) (z*B.fan+i)

theorem usable (v : Selected J O D T k c x t j l z) : Usable J k c (lo x) l z :=
  ⟨v.2.1.2.2.1,v.2.1.2.2.2.1,fun _ h => begun J O v h⟩

def position (c q z p : N M) := serial (fan c q) z p
def indexAt (c q l z p : N M) := position c q z p * chunk c q l

theorem in_range (v : Usable J k c q l z) (p : N M) (a : r<chunk c q l) :
    indexAt c q l z p+r < pow (Flow.block c q) := by
  let B := (plan c q).layout
  have i : position c q z p<B.count l := by
    rw [B.countS v.1]
    exact index_lt v.2.1 (slot_lt (fan_pos _ _) _)
  have h := index_lt i a
  change _ < B.count l * B.width l at h
  rw [B.exact_size (le_of_lt v.1),Plan.grid_size] at h
  exact h

theorem active_index (v : Usable J k c (lo x) l z) (p : N M) :
    Active C c x (indexAt c (lo x) l z p) := by
  obtain ⟨_,a,b,s,d⟩ := v.2.2 _ (slot_lt (fan_pos _ _) p)
  have g := in_range J v p s
  have u : Active C c x (indexAt c (lo x) l z p+b) :=
    Classical.byContradiction (fun t => d (empty_part J g t a))
  rcases leP (indexAt c (lo x) l z p) b with e|e
  · rw [e];exact u
  exact ⟨IU823FO.trans e u.1,.inr (tll (Sle.mp (split_before _ _ _ _ e)) u.2)⟩

theorem index_positive (g : Spaced s n (Chunks.offset c q)) (e : i<n) :
    indexAt c q l z (S (Spacing.endAt s i)) ≠ 0 := by
  have h := tll (g.strict i) (g.mid_le (Sle.mpr e))
  simp only [←Counting.mul_eq,Limit.mul_bridge] at h
  have f : S (Spacing.endAt s i) < fan c q := by rw [Chunks.arity]; exact h
  have b := IU823FO.trans (IU823FO.next _) f
  have a : 0<Spacing.endAt s i := tll (pow_pos _) (ll (leP _ _) (g.base i))
  have d : 0<position c q z (S (Spacing.endAt s i)) := by
    rw [position,serial,Chunks.slot,pred_s,ite_eq_left b]
    exact tll a (leQ _ _)
  exact Ne.symm (ne_of_lt (mul_pos d (chunk_pos _ _ _)))

theorem prefix_score (h : MonotoneLengths J O k) (v : Usable J k c q l z)
    (p₀ : 0<p) (u : p<s) (g : s≤fan c q)
    (d : Agree D D' (L J O k c q l z s)) (T : Real M) (b : Inside a) :
    level J O a D T k c q (chunk c q l) (position c q z p) =
      level J O a D' T k c q (chunk c q l) (position c q z p) := by
  have e : position c q z p<position c q z s := strictR _ (slot_strict p₀ u g)
  obtain ⟨w,y,b',t⟩ := started J (v.2.2 _ (slot_lt (fan_pos _ _) s))
  have f (D) : Inside (fun r => erased J O a D T k c q (indexAt c q l z p+r)) :=
    graph_exists (erasedD J O b T _ _ _ (RV.const _) ((Num.const _).add (Num.norm (V.root M))))
  unfold level
  apply congrArg (fun i => (plan c q).inverse*i)
  apply sigma_eq (f D) (f D')
  intro r a'
  exact erased_prefix J O h w t (tll (index_lt e a') (leP _ _)) d T a

end Book
end Visits
end MartinLR.Transfer

