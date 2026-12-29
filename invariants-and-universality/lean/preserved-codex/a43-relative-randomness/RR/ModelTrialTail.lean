import RR.ModelStageLimit
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

open Trial

theorem discarded_rate (u : ChoiceDef M P) (t : nested P)
    (v : ∀ i, ∃ j, Local j (P i)) (y : ∀ i, Thin (P i) (ninth M))
    {d : N M} (l : ev (ninth M) ≤ d) (e n : N M) :
    Thin (excessive (err (moves (pow_pos d) (pow_pos e)) (fun x => ¬discarded P x) n) d n)
      (ev n) := by
  let a := moves (pow_pos d) (pow_pos e)
  let K := fun i => excessive (err a (left P i) n) d n
  have g : ChoiceDef M K :=
    fun i x => (Num.const _).le (stretchD (familyErr a u i (Num.const _) x) (Num.const _))
  have s : nested K := fun q x b => ll b (stretch_mono _ (left_shrinks u t a n q x))
  have w (i) : Budget (err a (left P i) n) d n := by
    obtain ⟨j,h⟩ := v i
    exact clopen_rate (leftR u _) (complementL h) ((y i).sub fun _ b => not_not.mp b) l e n
  have r (i) : Overt (K i) := by
    obtain ⟨j,h,_⟩ := w i
    exact (excessiveL h d n).overt
  have p (i) : Thin (K i) (ev n) := tail_price (F:=err a (left P i) n)
    (fun x => errD a (leftR u i) (Num.const _) x) (w i)
  apply (union_price g s r p).sub
  intro x h
  obtain ⟨i,j⟩ := limiting a u t n x
  exact ⟨i,ll h (stretch_mono _ j)⟩

/-- The actual good domain need not be clopen. The same internal rate
applies on its entire complement, using increasing finite approximants. -/
theorem trial_tail {E : Real M} {d e b : N M} (h : ninth M ≤ b)
    (p : primaryWidth b ≤ d) (q : auxiliaryWidth b d ≤ e)
    (z : Bound E (S b)) (n : N M) :
    let G := residue (pow d) (pow e) E (S b)
    let a := moves (pow_pos d) (pow_pos e)
    Thin (fun x => pow (times n d) ≤ stretch (err a G n x) n) (ev n) := by
  have w := ninth_width _ h
  have u := Shift.budget_step (crowd_cap (west M) w p) (crowd_cap (north M) w q)
  exact discarded_rate (goneD (pow d) (pow e) E (S b)) (fun t => gone_mono _ _ _ _ t)
    (fun i => ⟨_,goneL _ _ _ _ i⟩)
    (fun i => cheaper (price_of_steps u z i) h) (power_width b d h p) e n

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
