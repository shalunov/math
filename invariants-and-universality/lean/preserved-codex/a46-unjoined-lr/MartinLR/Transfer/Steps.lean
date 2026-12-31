import MartinLR.Transfer.CDF
import MartinLR.Grid.Tables

/-! Build the scalar graph from a positive rational step density on
a finite dyadic partition. Overall scaling cancels. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 120000
set_option maxRecDepth 800
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

variable {d k i : N M}

structure Steps (M : Model.{u}) where
  depth : N M
  w : Fn M
  valid : Inside w
  pos : ∀ i, i < pow depth → 0 < w i
  ratio : ∀ i, i < pow depth → ∀ j, j < pow depth → w i ≤ 3*w j

namespace Steps
variable (A : Steps M)
def total := sigma (pow A.depth) A.w
def table (n : N M) :=
  flat (pow A.depth) (pow (cut n A.depth)) (fun i _ => pow A.depth * A.w i)

theorem total_pos : 0 < A.total := by
  have v := A.pos 0 (pow_pos _)
  have e : sigma 1 A.w = A.w 0 := by
    change sigma (S 0) A.w = _
    rw [sigmaS A.valid,sigma0 A.valid,zp]
  exact tll (by rwa [e] : 0 < sigma 1 A.w)
    (prefix_le A.valid (one_le_of_pos (pow_pos _)))

theorem defined (n : N M) : Inside (A.table n) := by
  let j := Num.norm (V.root M)
  exact graph_exists (flatD (V:=fun _ i _ => pow A.depth * A.w i)
    _ _ (timesD (Num.const _) ((FnV.fixed A.valid).call (Num.norm (V.last _)).up)) j)

theorem entry (a : i < pow A.depth) (b : j < pow k) :
    A.table (A.depth+k) (i*pow k+j) = pow A.depth*A.w i := by
  unfold table
  rw [←plus_eq,cut_plus]
  exact flat_entry (V:=fun i _ => pow A.depth*A.w i)
    (fun i _ => timesD (Num.const _) ((FnV.fixed A.valid).call i)) a b

theorem bounds (e : A.depth ≤ n) (h : i < pow n) :
    A.total ≤ 3*A.table n i ∧ A.table n i ≤ 3*A.total := by
  obtain ⟨k,rfl⟩ := apart e
  rw [plus_eq,powPlus] at h
  obtain ⟨l,p,j,q,rfl⟩ := decompose h
  rw [plus_eq,A.entry p q]
  constructor
  · rw [show 3*(pow A.depth*A.w l)=pow A.depth*(3*A.w l) by grind]
    exact sum_cap A.valid (fun _ r => A.ratio _ r _ p)
  unfold total
  rw [← sum_lmul _ A.valid]
  exact sigma_mono (inside_const _) (fnProd (inside_const _) A.valid)
    (fun _ r => A.ratio _ p _ r)

def law : Law M where
  depth := A.depth
  den := A.total
  w := A.table
  pos := A.total_pos
  defined := A.defined
  low _ e _ h := (A.bounds e h).1
  high _ e _ h := (A.bounds e h).2

theorem integral_at (p : i ≤ pow A.depth) (k : N M) :
    sigma (i*pow k) (A.table (A.depth+k)) =
      pow k * (pow A.depth * sigma i A.w) := by
  rw [←sum_blocks (A.defined _),←sum_lmul _ A.valid,
    ←sum_lmul _ (fnProd (inside_const _) A.valid)]
  apply sigma_eq (block_in (A.defined _) _)
    (fnProd (inside_const _) (fnProd (inside_const _) A.valid))
  intro b e
  have u : Inside (fun j => A.table (A.depth+k) (b*pow k+j)) :=
    graph_exists ((FnV.fixed (A.defined (A.depth+k))).call
      ((Num.const (b*pow k)).add (Num.norm (V.root M))))
  exact sigma_eq u (inside_const (pow A.depth*A.w b)) (n:=pow k)
    (fun _ r => A.entry (tll e p) r)

theorem normalized (e : A.depth ≤ n) :
    sigma (pow n) (A.table n) = pow n * A.total := by
  obtain ⟨k,rfl⟩ := apart e
  rw [plus_eq,powPlus,A.integral_at (refl _)]
  unfold total
  grind

end Steps
end CDF
end MartinLR.Transfer

