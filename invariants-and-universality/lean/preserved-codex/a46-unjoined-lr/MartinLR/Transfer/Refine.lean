import MartinLR.Transfer.Steps

/-! Consistency of the finite integral equations on refinement. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 200000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Steps
variable (A : Steps M) {k i l : N M}

theorem finer (e : A.depth ≤ n) (a : i < pow n) (b : j < pow k) :
    A.table (n+k) (i*pow k+j) = A.table n i := by
  obtain ⟨l,rfl⟩ := apart e
  rw [plus_eq,powPlus] at a
  obtain ⟨g,u,r,v,rfl⟩ := decompose a
  have t : r*pow k+j < pow (l+k) := by rw [powPlus]; exact index_lt v b
  rw [plus_eq,A.entry u v,show A.depth+l+k=A.depth+(l+k) by grind,
    show (g*pow l+r)*pow k+j=g*pow (l+k)+(r*pow k+j) by rw [powPlus];grind,A.entry u t]

theorem refine_sum (e : A.depth ≤ n) (a : i ≤ pow n) (k : N M) :
    sigma (i*pow k) (A.table (n+k)) = sigma i (A.table n) * pow k := by
  rw [←sum_blocks (A.defined _),←sum_rmul (A.defined _)]
  apply sigma_eq (block_in (A.defined _) _) (fnProd (A.defined _) (inside_const _))
  intro b h
  have u : Inside (fun j => A.table (n+k) (b*pow k+j)) :=
    graph_exists ((FnV.fixed (A.defined (n+k))).call
      ((Num.const (b*pow k)).add (Num.norm (V.root M))))
  rw [show A.table n b*pow k = pow k*A.table n b from times_comm _ _]
  exact sigma_eq u (inside_const (A.table n b)) (n:=pow k)
    (fun _ r => A.finer e (tll h a) r)

theorem scale (x k : N M) : x*pow k = stretch x k := by
  rw [←mul_eq,times_comm]
  change times (stretch 1 k) x = _
  rw [times_shift,times_comm,times_one]

theorem rank_span (x : Real M) (n k : N M) :
    rank x n*pow k ≤ rank x (n+k) ∧ S (rank x (n+k)) ≤ S (rank x n)*pow k := by
  rw [scale,scale]
  exact ⟨rankLower _ _ _,Sle.mpr (rank_grow _ (next _) _)⟩

theorem narrow (e : A.depth ≤ n) (l : n ≤ m)
    (p : Cell A.total (A.table m) (rank a m) (rank y m)) :
    Cell A.total (A.table n) (rank a n) (rank y n) := by
  obtain ⟨k,rfl⟩ := apart l
  rw [plus_eq] at p
  obtain ⟨b,t⟩ := rank_span a n k
  obtain ⟨u,v⟩ := rank_span y n k
  constructor
  · apply dropR (pow_pos k)
    rw [succ_add] at t
    have z := ll (prefix_le (A.defined (n+k)) u) (ll p.1 (mul_rle t A.total))
    rw [A.refine_sum e (le_of_lt (rank_bound _ _)),succ_add,
      show (rank a n+1)*pow k*A.total=(rank a n+1)*A.total*pow k by grind] at z
    exact z
  apply dropR (pow_pos k)
  have z := ll (mul_rle b A.total) (ll p.2 (prefix_le (A.defined (n+k)) v))
  rw [A.refine_sum e (Sle.mpr (rank_bound _ _)),
    show rank a n*pow k*A.total=rank a n*A.total*pow k by grind] at z
  exact z

end Steps
end CDF
end MartinLR.Transfer

