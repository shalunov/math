import MartinLR.Transfer.ExactInverse

/-! Bilinear form of the finite inverse inequality for successive
conditional means. Coefficients on both sides are internal integers. -/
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

theorem pair (e : f i*g i=v) (b : f j*g j=v) (P : Fn M) :
    2*v*P i*P j ≤ P i*P i*f i*g j+g i*(P j*P j*f j) := by
  have l := four (P i*P i*f i*g j) (g i*(P j*P j*f j))
  rw [show 4*(P i*P i*f i*g j*(g i*(P j*P j*f j)))=
      2*v*P i*P j*(2*v*P i*P j) by grind] at l
  apply (total _ _).resolve_right
  intro z
  exact nlt l (llt (mul_rle (le_of_lt z) _) (mul_llt (llt (zle _) z) z))

theorem schwarz (df : Inside f) (dg : Inside g) (t : Inside P)
    (e : ∀ i, i < n → f i*g i=v) :
    v*(sigma n P*sigma n P) ≤ sigma n (fun i => P i*P i*f i)*sigma n g := by
  let q := fun i => P i*P i*f i
  have u : Inside q := fnProd (fnProd t t) df
  have z (i) (b : i<n) : (2*v*P i)*sigma n P ≤
      q i*sigma n g+g i*sigma n q := by
    rw [←sum_lmul _ t,←sum_lmul _ dg,←sum_lmul _ u,
      ←sum_add (fnProd (inside_const _) dg) (fnProd (inside_const _) u)]
    exact sigma_mono (fnProd (inside_const _) t)
      (fnPlus (fnProd (inside_const _) dg) (fnProd (inside_const _) u))
      (fun j a => pair (e i b) (e j a) P)
  have l := sigma_mono (fnProd (fnProd (inside_const _) t) (inside_const _))
    (fnPlus (fnProd u (inside_const _)) (fnProd dg (inside_const _))) z
  rw [sum_rmul (fnProd (inside_const _) t),sum_lmul _ t,
    sum_add (fnProd u (inside_const _)) (fnProd dg (inside_const _)),
    sum_rmul u,sum_rmul dg] at l
  apply dropL (show (0:N M)<2 from ltS.mpr (zle _))
  rw [show 2*v*sigma n P*sigma n P=2*(v*(sigma n P*sigma n P)) by grind,
    show sigma n q*sigma n g+sigma n g*sigma n q=2*(sigma n q*sigma n g) by grind] at l
  exact l

theorem pass (h : Block.Table H) (df : Inside f) (p : Inside P) (q : Inside Q)
    (rows : ∀ i, i<n → sigma n (H i) = c)
    (cols : ∀ j, j<n → sigma n (fun i => H i j) = f j)
    (forced : ∀ i j, i<n → j<n → 0 < H i j → Q j ≤ P i) :
    sigma n (fun i => Q i*f i) ≤ sigma n P*c := by
  let V := fun i j => Q j*H i j
  have u : Block.Table V := fun i j => timesD ((FnV.fixed q).call j) (h i j)
  have first : sigma n (fun i => Q i*f i) = sigma n (fun i => sigma n (V i)) := by
    rw [show sigma n (fun i => sigma n (V i)) =
        sigma n (fun j => sigma n (fun i => V i j)) from Block.exchange u n n]
    apply sigma_eq (fnProd q df) (Block.Table.sums (Block.Table.flip u) n)
    intro j b
    rw [←cols j b]
    exact (sum_lmul (Q j) (Block.Table.row (F:=fun i j => H j i) (Block.Table.flip h) j) n).symm
  rw [first,←sum_rmul p]
  apply sigma_mono (u.sums n) (fnProd p (inside_const _))
  intro i a
  rw [←rows i a,←sum_lmul _ (h.row i)]
  apply sigma_mono (u.row i) (fnProd (inside_const _) (h.row i))
  intro j b
  unfold V
  rcases zle (H i j) with e|e
  · rw [←e,←mul_eq,←mul_eq,times_zero,times_zero]; exact refl _
  exact mul_rle (forced _ _ a b e) _

end Comparison
end Mesh
end Kernel
end CDF
end MartinLR.Transfer
