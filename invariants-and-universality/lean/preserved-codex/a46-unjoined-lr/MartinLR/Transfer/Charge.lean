import MartinLR.Transfer.Cauchy

/-! Passing a forced event through a finite rational kernel. A kernel
H is written in units for which each input cell has c tickets. -/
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
variable {g : Fn M} {i j d b₀ a₀ : N M} {P Q : N M → Prop}
  {H : N M → Fn M}
def cost (f : Fn M) (Q : N M → Prop) (n : N M) :=
  sigma n (fun j => ind Q j*f j)

theorem transport (h : Block.Table H) (df : Inside f) (p : LocalPred M P) (q : LocalPred M Q)
    (rows : ∀ i, i<n → sigma n (H i) = c)
    (cols : ∀ j, j<n → sigma n (fun i => H i j) = f j)
    (forced : ∀ i j, i<n → j<n → 0 < H i j → Q j → P i) :
    cost f Q n ≤ tally P n*c := by
  let V := fun i j => ind Q j*H i j
  have u : Block.Table V :=
    fun i j => timesD ((FnV.fixed (indD q)).call j) (h i j)
  have first : cost f Q n = sigma n (fun i => sigma n (V i)) := by
    rw [show sigma n (fun i => sigma n (V i)) =
        sigma n (fun j => sigma n (fun i => V i j)) from Block.exchange u n n]
    apply sigma_eq (fnProd (indD q) df) (Block.Table.sums (Block.Table.flip u) n)
    intro j b
    rw [←cols j b]
    exact (sum_lmul (ind Q j) (Block.Table.row (F:=fun i j => H j i) (Block.Table.flip h) j) n).symm
  rw [first,←ind_sum,←sum_rmul (indD p)]
  apply sigma_mono (u.sums n) (fnProd (indD p) (inside_const _))
  intro i a
  rw [←rows i a,←sum_lmul _ (h.row i)]
  apply sigma_mono (u.row i) (fnProd (inside_const _) (h.row i))
  intro j b
  unfold V
  by_cases z : Q j
  · rcases zle (H i j) with e|e
    · rw [←e,←mul_eq,←mul_eq,times_zero,times_zero]; exact refl _
    simp only [ind,ite_eq_left z,ite_eq_left (forced i j a b e z)]
    exact refl _
  rw [show ind Q j = 0 from ite_eq_right z,←mul_eq,times0]
  exact zle _

theorem transfer (h : Block.Table H) (df : Inside f) (dg : Inside g)
    (p : LocalPred M P) (q : LocalPred M Q)
    (rows : ∀ i, i<n → sigma n (H i) = c)
    (cols : ∀ j, j<n → sigma n (fun i => H i j) = f j)
    (recip : ∀ i, i<n → f i*g i=v) (pos : 0 < v)
    (energy : d*(c*sigma n g) ≤ b₀*(v*n))
    (forced : ∀ i j, i<n → j<n → 0 < H i j → Q j → P i) :
    d*(tally Q n*tally Q n) ≤ b₀*(tally P n*n) := by
  have w := transport h df p q rows cols forced
  have a := ll (cauchy df dg q recip) (mul_rle w (sigma n g))
  apply dropL pos
  rw [show v*(d*(tally Q n*tally Q n))=d*(v*(tally Q n*tally Q n)) by grind]
  apply ll (mul_lle d a)
  rw [show d*(tally P n*c*sigma n g)=tally P n*(d*(c*sigma n g)) by grind,
    show v*(b₀*(tally P n*n))=tally P n*(b₀*(v*n)) by grind]
  exact mul_lle _ energy

theorem step_cost (A : Steps M) (e : A.depth ≤ n)
    (p : LocalPred M P) (q : LocalPred M Q) (dg : Inside g)
    (recip : ∀ i, i<pow n → A.table n i*g i=v) (pos : 0 < v)
    (energy : d*(A.total*sigma (pow n) g) ≤ b₀*(v*pow n))
    (forced : ∀ i j, i<pow n → j<pow n → Cell A.total (A.table n) i j → Q j → P i) :
    d*(tally Q (pow n)*tally Q (pow n)) ≤ b₀*(tally P (pow n)*pow n) :=
  transfer (Overlap.jointD A.total (A.defined n)) (A.defined n) dg p q
    (fun _ i => Overlap.row (A.defined n) (A.normalized e) i)
    (fun _ j => Overlap.column (A.defined n) (A.normalized e) j)
    recip pos energy
    (fun i j a b t => forced i j a b (Overlap.support (A.defined n) t))

end Charge
end CDF
end MartinLR.Transfer

