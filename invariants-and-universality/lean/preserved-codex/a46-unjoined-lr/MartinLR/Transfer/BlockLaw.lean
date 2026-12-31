import MartinLR.Transfer.Digits

/-! Exact squared inverse estimate for a whole signed block. The
only relation in the forcing condition is the finite conditional
integral equation on ordinal row prefixes. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 160000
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

open Charge
variable {P Q E : N M → Prop} {b₀ d : N M}

theorem tickets (b : 0<b₀) (e : LocalPred M E) (p : 2≤d)
    (t : volume b₀ h=n)
    (s : Tilt.Heights (tally E n) (tally (no E) n) n d u v) :
    ∃ H k, Block.Table H ∧ 0<k ∧
      (∀ i, i<n → sigma n (H i) = k*(n*d)) ∧
      (∀ j, j<n → sigma n (fun i => H i j) = k*weight E u v j) ∧
      (∀ i j, i<n → j<n → 0<H i j → Fits h b₀ (weight E u v) i j) := by
  subst n
  let m := volume b₀ h
  have a := Charge.split e m
  obtain ⟨c,g⟩ := Tilt.pos a (vol_pos b h) p s
  have d' : ∀ i, i<m → 0<weight E u v i := by
    intro i _
    unfold Charge.weight
    split <;> assumption
  obtain ⟨z,k,r,w⟩ := build (weightD e u v) b d'
  have m' : 0<m := vol_pos b h
  refine ⟨_,k*m,w.defined,mul_pos w.pos m',?_,w.cols,fun _ _ l q => follows r l q⟩
  intro i l
  rw [w.rows i l,Charge.total_weight e]
  have z := (Tilt.balance a s).1
  simp only [←Counting.mul_eq,Limit.mul_bridge] at z
  rw [z]
  change k*(m*(m*d)) = k*m*(m*d)
  grind

theorem signed_cost (b : 0<b₀) (e : LocalPred M E) (p : 2≤d)
    (t : volume b₀ h=n) (p' : LocalPred M P) (q : LocalPred M Q)
    (s : Tilt.Heights (tally E n) (tally (no E) n) n d u v)
    (forced : ∀ i j, i<n → j<n → Fits h b₀ (weight E u v) i j → Q j → P i) :
    d*d*(tally Q n*tally Q n) ≤ (d*d+1)*(tally P n*n) := by
  obtain ⟨H,k,w,l,a,r,c⟩ := tickets b e p t s
  have pos : 0<n := t ▸ vol_pos b h
  exact Charge.signed w p' q e pos p l s a r
    (fun i j u v z => forced i j u v (c _ _ u v z))

end Kernel
end CDF
end MartinLR.Transfer

