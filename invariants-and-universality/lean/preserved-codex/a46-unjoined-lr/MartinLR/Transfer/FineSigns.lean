import MartinLR.Transfer.Stabilize

/-! Repeated refinement preserves the event, its two tilts and the
interval of eligible probabilities. -/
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


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

open Charge
variable {d : N M} {E Q : N M → Prop}
def count (n h : N M) := volume (pow n) h
def expand (n k h : N M) := liftEvent (pow n) (pow k) h
def reduced (n k h : N M) := shrink (pow n) (pow k) h

theorem composition (t : w<count (n+(l+k)) h) :
    reduced n (l+k) h w=reduced n l h (reduced (n+l) k h w) := by
  obtain ⟨R,rfl⟩ := represented t
  unfold reduced
  rw [project,←show n+l+k=n+(l+k) by grind,project,project]

theorem count_add (n k h : N M) : count (n+k) h = count k h*count n h := by
  unfold count
  rw [powPlus,volume_eq]

theorem count_pos (n h : N M) : 0<count n h := vol_pos (pow_pos _) h

theorem mass_expand (n k h : N M) (e : LocalPred M E) :
    tally (expand n k h E) (count (n+k) h)=count k h*tally E (count n h) := by
  unfold count
  rw [powPlus]
  exact mass _ _ _ e

theorem upper (e : LocalPred M E) (p : 2≤d) (n : N M) :
    Tilt.Heights (tally E n) (tally (no E) n) n d (n*d+tally (no E) n)
      (IU823FO.cut (n*d) (tally E n)) := by
  unfold Tilt.Heights
  simp only [←Counting.mul_eq,Limit.mul_bridge]
  exact .inl ⟨trivial,(comm _ _).trans (restore (enough e _ p))⟩

theorem lower (e : LocalPred M E) (p : 2≤d) (n : N M) :
    Tilt.Heights (tally E n) (tally (no E) n) n d
      (IU823FO.cut (n*d) (tally (no E) n)) (n*d+tally E n) := by
  unfold Tilt.Heights
  simp only [←Counting.mul_eq,Limit.mul_bridge]
  exact .inr ⟨(comm _ _).trans (restore (enough (noD e) _ p)),trivial⟩

theorem plus_expand (e : LocalPred M E) (p : 2≤d) (n k h : N M) :
    up (expand n k h E) (count (n+k) h) d=scaled h n k (up E (count n h) d) := by
  unfold count
  rw [powPlus]
  exact plus_lift _ _ _ e p

theorem minus_expand (e : LocalPred M E) (p : 2≤d) (n k h : N M) :
    down (expand n k h E) (count (n+k) h) d=scaled h n k (down E (count n h) d) := by
  unfold count
  rw [powPlus]
  exact minus_lift _ _ _ e p

theorem span (e : LocalPred M E) (lo : count n h≤4*tally E (count n h))
    (hi : 2*tally E (count n h)≤count n h) (k : N M) :
    count (n+k) h≤4*tally (expand n k h E) (count (n+k) h) ∧
    2*tally (expand n k h E) (count (n+k) h)≤count (n+k) h := by
  rw [mass_expand _ _ _ e,count_add,
    show 4*(count k h*tally E (count n h))=count k h*(4*tally E (count n h)) by grind,
    show 2*(count k h*tally E (count n h))=count k h*(2*tally E (count n h)) by grind]
  exact ⟨mul_lle _ lo,mul_lle _ hi⟩

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
