import MartinLR.Transfer.Bilinear

/-! A single signed finite-ticket estimate with arbitrary coefficients. -/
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
variable {d a₀ μ : N M} {E : N M → Prop} {P Q : Fn M}
namespace Comparison

theorem combine (hp : Block.Table H) (p : Inside P) (q : Inside Q)
    (df : Inside f) (dg : Inside g)
    (rows : ∀ i, i<n → sigma n (H i)=c)
    (cols : ∀ j, j<n → sigma n (fun i => H i j)=f j)
    (recip : ∀ i, i<n → f i*g i=v) (pos : 0<v)
    (energy : d*(c*sigma n g) ≤ b*(v*n))
    (u : ∀ i j, i<n → j<n → 0<H i j → a*(Q j*Q j) ≤ μ*P i) :
    d*(a*(sigma n Q*sigma n Q)) ≤ b*(μ*(sigma n P*n)) := by
  have x := pass hp df (fnProd (inside_const _) p)
    (fnProd (inside_const _) (fnProd q q)) rows cols u
  rw [sum_lmul _ p,
    show (fun i => a*(Q i*Q i)*f i)=(fun i => a*(Q i*Q i*f i)) by funext; grind,
    sum_lmul _ (fnProd (fnProd q q) df)] at x
  have z := mul_lle a (schwarz df dg q recip)
  rw [show a*(sigma n (fun i => Q i*Q i*f i)*sigma n g) =
    a*sigma n (fun i => Q i*Q i*f i)*sigma n g by grind] at z
  have r := ll z (mul_rle x (sigma n g))
  apply dropL pos
  rw [show v*(d*(a*(sigma n Q*sigma n Q)))=d*(a*(v*(sigma n Q*sigma n Q))) by grind]
  apply ll (mul_lle d r)
  rw [show d*(μ*sigma n P*c*sigma n g)=μ*sigma n P*(d*(c*sigma n g)) by grind,
    show v*(b*(μ*(sigma n P*n)))=μ*sigma n P*(b*(v*n)) by grind]
  exact mul_lle _ energy

theorem signed_mesh (l : 0<w) (e : LocalPred M E) (p : 2≤d)
    (t : volume w h=n) (r : Inside P) (q : Inside Q)
    (z : Tilt.Heights (tally E n) (tally (no E) n) n d u v)
    (forced : ∀ i j, i<n → j<n → Fits h w (weight E u v) i j →
      a*(Q j*Q j) ≤ μ*P i) :
    d*d*(a*(sigma n Q*sigma n Q)) ≤ (d*d+1)*(μ*(sigma n P*n)) := by
  obtain ⟨H,k,hp,s,rows,cols,c⟩ := tickets l e p t z
  have i := Charge.split e n
  obtain ⟨b,w'⟩ := Tilt.pos i (t ▸ vol_pos l h) p z
  apply combine hp r q (fnProd (inside_const k) (weightD e u v)) (weightD e v u)
    rows cols _ (mul_pos s (mul_pos b w')) _ (fun _ _ x y u => forced _ _ x y (c _ _ x y u))
  · intro j _
    rw [show k*weight E u v j*weight E v u j=k*(weight E u v j*weight E v u j)
      by grind,reciprocal]
  have r' := Tilt.inverse_square i p z
  simp only [←Counting.mul_eq,Limit.mul_bridge] at r'
  change d*d*(d*(tally E n*v+tally (no E) n*u)) ≤ (d*d+1)*(u*v) at r'
  rw [Charge.total_weight e,show d*d*(k*(n*d)*(tally E n*v+tally (no E) n*u))=
    k*n*(d*d*(d*(tally E n*v+tally (no E) n*u))) by grind,
    show (d*d+1)*(k*(u*v)*n)=k*n*((d*d+1)*(u*v)) by grind]
  exact mul_lle _ r'

theorem mesh (e : LocalPred M E) (r : Inside P) (q : Inside Q)
    (p : 2≤d) (side : Prop) (b : 0<w) (t : volume w h=n)
    (u : ∀ i j, i<n → j<n → Fits h w (density side E n d) i j →
      a*(Q j*Q j) ≤ μ*P i) :
    d*d*(a*(sigma n Q*sigma n Q)) ≤ (d*d+1)*(μ*(sigma n P*n)) := by
  unfold density at u
  split at u
  · exact signed_mesh b e p t r q (upper e p _) u
  exact signed_mesh b e p t r q (lower e p _) u

end Comparison
end Mesh
end Kernel
end CDF
end MartinLR.Transfer
