import MartinLR.Transfer.ExactFair

/-! The squared inverse bound for clopen observations of arbitrary
precision on the exact array graph. -/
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
variable {d : N M} {E P Q : N M → Prop}

def density (side : Prop) (E : N M → Prop) (n d : N M) :=
  if side then up E n d else down E n d

theorem regular (side : Prop) (e : LocalPred M E) (p : 2≤d) (n h : N M) :
    Regular h n (density side E (count n h) d) := by
  unfold density
  split
  · exact signed_regular e p (upper e p _)
  exact signed_regular e p (lower e p _)

theorem mesh_cost (e : LocalPred M E) (r : LocalPred M P) (q : LocalPred M Q)
    (p : 2≤d) (side : Prop) (b : 0<w) (t : volume w h=n)
    (u : ∀ i j, i<n → j<n → Fits h w (density side E n d) i j → Q j → P i) :
    d*d*(tally Q n*tally Q n) ≤ (d*d+1)*(tally P n*n) := by
  unfold density at u
  split at u
  · exact signed_cost b e p t r q (upper e p _) u
  exact signed_cost b e p t r q (lower e p _) u

theorem inverse_exact (e : LocalPred M E) (r : LocalPred M P) (q : LocalPred M Q)
    (p : 2≤d) (side : Prop) (l : N M)
    (u : ∀ R B, Exact h n (density side E (count n h) d) R B →
      Q (pack (n+l) B h) → P (pack (n+l) R h)) :
    let t := count (n+l) h
    d*d*(tally Q t*tally Q t) ≤ (d*d+1)*(tally P t*t) := by
  have v := regular side e p n h
  let H := fun i j (_ : N M) => Q j → P i
  have a : Pred3D H := fun i j _ => (q j).imp (r i)
  obtain ⟨k,w⟩ := force_cells (l:=l) v v a (fun R B _ b _ => u R B b)
  let m := count (n+(l+k)) h
  have b : volume (pow (n+l)*pow k) h=m := by
    rw [←powPlus,show n+l+k=n+(l+k) by grind]; rfl
  simp only [b] at w
  have z : density side (expand n (l+k) h E) m d =
      scaled h n (l+k) (density side E (count n h) d) := by
    unfold density
    split
    · exact plus_expand e p _ _ _
    exact minus_expand e p _ _ _
  have f := mesh_cost (eventD (pow n) (pow (l+k)) h e)
    (eventD (pow (n+l)) (pow k) h r) (eventD (pow (n+l)) (pow k) h q) p side
    (mul_pos (pow_pos (n+l)) (pow_pos k)) b (by
      intro i j x y u
      change Fits _ _ (density side (expand n (l+k) h E) m d) i j at u
      rw [z] at u
      exact w i j j x y y u u)
  change d*d*(tally (expand (n+l) k h Q) m*tally (expand (n+l) k h Q) m) ≤
    (d*d+1)*(tally (expand (n+l) k h P) m*m) at f
  unfold m at f
  rw [←show n+l+k=n+(l+k) by grind,mass_expand _ _ _ q,mass_expand _ _ _ r,
    count_add (n+l)] at f
  let t := count (n+l) h
  let c := count k h
  apply dropL (mul_pos (count_pos k h) (count_pos k h))
  rw [show d*d*(c*tally Q t*(c*tally Q t))=c*c*(d*d*(tally Q t*tally Q t)) by grind,
    show (d*d+1)*(c*tally P t*(c*t))=c*c*((d*d+1)*(tally P t*t)) by grind] at f
  exact f

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
