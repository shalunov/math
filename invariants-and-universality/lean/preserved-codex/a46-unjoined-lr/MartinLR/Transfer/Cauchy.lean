import MartinLR.Transfer.Overlap

/-! Exact finite Cauchy inequality on positive rational weights and
their scaled reciprocals. All indices and sums are internal. -/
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


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Charge
variable {g h : Fn M} {i j d b₀ a₀ : N M} {P Q : N M → Prop}

theorem four (x y : N M) : 4*(x*y) ≤ (x+y)*(x+y) := by
  rcases total x y with e|e
  · obtain ⟨z,rfl⟩ := apart e
    rw [plus_eq,show (x+(x+z))*(x+(x+z))=4*(x*(x+z))+z*z by grind]
    exact leP _ _
  obtain ⟨z,rfl⟩ := apart (le_of_lt e)
  rw [plus_eq,show (y+z+y)*(y+z+y)=4*((y+z)*y)+z*z by grind]
  exact leP _ _

theorem cross (e : f i*g i=v) (b : f j*g j=v) : 2*v ≤ f i*g j+f j*g i := by
  have l := four (f i*g j) (f j*g i)
  rw [show 4*(f i*g j*(f j*g i))=2*v*(2*v) by grind] at l
  apply (total _ _).resolve_right
  intro z
  exact nlt l (llt (mul_rle (le_of_lt z) _) (mul_llt (llt (zle _) z) z))

def ind (P : N M → Prop) (i : N M) : N M := if P i then 1 else 0

theorem indD (d : LocalPred M P) : Inside (ind P) :=
  graph_exists (Num.cond (d (Num.norm (V.root M))) (Num.const _) (Num.const _))

theorem ind_sum (P : N M → Prop) (n : N M) : sigma n (ind P) = tally P n :=
  Energy.tally_eq _ _

theorem one_cross (e : f i*g i=v) (b : f j*g j=v) (P : N M → Prop) :
    (2*v*ind P i)*ind P j ≤ (ind P i*f i)*g j+g i*(ind P j*f j) := by
  by_cases a : P i
  · by_cases t : P j
    · simp only [ind,ite_eq_left a,ite_eq_left t]
      rw [show 2*v*1*1=2*v by grind,
        show 1*f i*g j+g i*(1*f j)=f i*g j+f j*g i by grind]
      exact cross e b
    rw [show ind P j=0 from ite_eq_right t,←mul_eq,times_zero]
    exact zle _
  rw [show ind P i=0 from ite_eq_right a,show 2*v*0*ind P j=0 by grind]
  exact zle _

theorem cauchy (df : Inside f) (dg : Inside g) (d : LocalPred M P)
    (e : ∀ i, i < n → f i*g i=v) :
    v*(tally P n*tally P n) ≤ sigma n (fun i => ind P i*f i)*sigma n g := by
  let q := fun i => ind P i*f i
  have t := indD d
  have u : Inside q := fnProd t df
  have z (i) (b : i<n) : (2*v*ind P i)*tally P n ≤
      q i*sigma n g+g i*sigma n q := by
    rw [← ind_sum,←sum_lmul _ t,←sum_lmul _ dg,←sum_lmul _ u,
      ←sum_add (fnProd (inside_const _) dg) (fnProd (inside_const _) u)]
    exact sigma_mono (fnProd (inside_const _) t)
      (fnPlus (fnProd (inside_const _) dg) (fnProd (inside_const _) u))
      (fun j a => one_cross (e i b) (e j a) P)
  have l := sigma_mono (fnProd (fnProd (inside_const _) t) (inside_const _))
    (fnPlus (fnProd u (inside_const _)) (fnProd dg (inside_const _))) z
  rw [sum_rmul (fnProd (inside_const _) t),sum_lmul _ t,ind_sum,
    sum_add (fnProd u (inside_const _)) (fnProd dg (inside_const _)),
    sum_rmul u,sum_rmul dg] at l
  apply dropL (show (0:N M)<2 from ltS.mpr (zle _))
  rw [show 2*v*tally P n*tally P n=2*(v*(tally P n*tally P n)) by grind,
    show sigma n q*sigma n g+sigma n g*sigma n q=2*(sigma n q*sigma n g) by grind] at l
  exact l

end Charge
end CDF
end MartinLR.Transfer

