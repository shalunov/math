import MartinLR.Transfer.Charge

/-! The signed block estimate, including an arbitrary common
denominator, for a finite integral kernel with the prescribed marginals. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Charge
variable {h k d r₀ : N M} {P Q E : N M → Prop}
  {H : N M → Fn M}
def no (E : N M → Prop) (i : N M) := ¬E i
theorem noD (e : LocalPred M E) : LocalPred M (no E) := fun i => (e i).neg
theorem split (e : LocalPred M E) (n) : tally E n+tally (no E) n=n := by
  apply Card.eq _ (segment_card n)
  apply (tally_card e n).add (tally_card (noD e) n) (fun _ a b => b.1 a.1)
  intro x
  constructor
  · intro l
    exact (em (E x)).imp (fun b => ⟨b,l⟩) (fun b => ⟨b,l⟩)
  exact fun b => b.elim And.right And.right

def weight (E : N M → Prop) (u v : N M) (i : N M) := if E i then u else v
theorem weightD (e : LocalPred M E) (u v) : Inside (weight E u v) :=
  graph_exists (Num.cond (e (Num.norm (V.root M))) (Num.const _) (Num.const _))

theorem total_weight (e : LocalPred M E) (u v n) :
    sigma n (weight E u v) = tally E n*u+tally (no E) n*v := by
  rw [←ind_sum,←ind_sum,←sum_rmul (indD e),←sum_rmul (indD (noD e)),
    ←sum_add (fnProd (indD e) (inside_const _)) (fnProd (indD (noD e)) (inside_const _))]
  apply sigma_eq (weightD e _ _)
    (fnPlus (fnProd (indD e) (inside_const _)) (fnProd (indD (noD e)) (inside_const _)))
  intro i _
  by_cases b : E i
  · simp only [weight,ind,no,ite_eq_left b]
    grind
  simp only [weight,ind,no,ite_eq_right b]
  grind

theorem reciprocal (E : N M → Prop) (u v i : N M) :
    weight E u v i*weight E v u i=u*v := by
  unfold weight
  split
  · rfl
  exact times_comm _ _

theorem signed (hp : Block.Table H) (p : LocalPred M P) (q : LocalPred M Q)
    (e : LocalPred M E) (t : 0 < n) (l : 2 ≤ d) (s : 0 < k)
    (z : Tilt.Heights (tally E n) (tally (no E) n) n d u v)
    (rows : ∀ i, i<n → sigma n (H i) = k*(n*d))
    (cols : ∀ j, j<n → sigma n (fun i => H i j) = k*weight E u v j)
    (forced : ∀ i j, i<n → j<n → 0 < H i j → Q j → P i) :
    d*d*(tally Q n*tally Q n) ≤ (d*d+1)*(tally P n*n) := by
  have a := split e n
  obtain ⟨b,c⟩ := Tilt.pos a t l z
  apply transfer hp (fnProd (inside_const k) (weightD e u v)) (weightD e v u) p q rows cols
    _ (mul_pos s (mul_pos b c)) _ forced
  · intro i _
    rw [show k*weight E u v i*weight E v u i=k*(weight E u v i*weight E v u i)
      by grind,reciprocal]
  have r := Tilt.inverse_square a l z
  simp only [←Counting.mul_eq,Limit.mul_bridge] at r
  change d*d*(d*(tally E n*v+tally (no E) n*u)) ≤ (d*d+1)*(u*v) at r
  rw [total_weight e,show d*d*(k*(n*d)*(tally E n*v+tally (no E) n*u))=
    k*n*(d*d*(d*(tally E n*v+tally (no E) n*u))) by grind,
    show (d*d+1)*(k*(u*v)*n)=k*n*((d*d+1)*(u*v)) by grind]
  exact mul_lle _ r

end Charge
end CDF
end MartinLR.Transfer

