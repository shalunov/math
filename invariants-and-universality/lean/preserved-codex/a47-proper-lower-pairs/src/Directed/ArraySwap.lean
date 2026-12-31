import Directed.EmbeddingEstimates
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Tensor
open Predictor Product.PrimeRow
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 200000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}
open FirstJump.Internal.Estimates (Matrix interchange singleton_sum)
open PrefixGap
variable {P₁ P₂ : Track M}

theorem rearrange {π : Fn M} (v : Inside π) (u : Inside f)
    (l : ∀ i, i < k → π i < k)
    (h : ∀ i j, i < k → j < k → π i = π j → i = j)
    (s : ∀ j, j < k → ∃ i, i < k ∧ π i = j) :
    sigma k (fun i => f (π i)) = sigma k f := by
  let g := fun i j => if π i = j then f j else 0
  have w : Matrix g := fun i j => Num.cond (((FnV.fixed v).call i).eq j)
    ((FnV.fixed u).call j) (Num.const _)
  have w' : Matrix (fun j i => g i j) := fun j i => w i j
  have a (i) (t : i < k) : sigma k (g i) = f (π i) := by
    have z : g i = fun j => if π i = j then f (π i) else 0 := by
      funext j
      unfold g
      split
      · rename_i e
        rw [e]
      rfl
    rw [z,singleton_sum _ _ _ (l i t)]
  have b (j) (t : j < k) : sigma k (fun i => g i j) = f j := by
    obtain ⟨i,y,e⟩ := s j t
    have p : Inside (fun z => if i = z then f j else 0) :=
      graph_exists (Num.cond ((Num.const _).eq (Num.norm (V.root M))) (Num.const _) (Num.const _))
    refine (sigma_eq (Matrix.row (f:=fun j i => g i j) w' j) p ?_).trans (singleton_sum i _ k y)
    intro z d
    have r : π z = j ↔ i = z :=
      ⟨fun a => h _ _ y d (e.trans a.symm),fun a => a ▸ e⟩
    simp only [g,r]
  exact ((sigma_eq (Matrix.total w _) (fnComp u v) a).symm.trans
    (FirstJump.Internal.Estimates.interchange w k k)).trans (sigma_eq (Matrix.total (f:=fun j i => g i j) w' _) u b)

def basket (k n : N M) (f : Fn M) :=
  IU823FO.tab n (fun l => sigma k (fun i => atRow (f i) l))

theorem basketD {F : Γ → Fn M} (k n : N M) (r : FnV A F) :
    Num A (fun z => basket k n (F z)) :=
  let i := Num.norm (V.last A.up)
  let l := (Num.norm (V.last A)).up
  (Num.const (A:=A) n).tab (r:=fun z l => sigma k (fun i => atRow (F z i) l))
    (sigmaD (A:=A.up) (F:=fun z i => atRow (F z.1 i) (asN M z.2)) (Num.const k)
      ((r.up.up.call i).look l))

theorem basket_row (v : Inside f) (k : N M) (l : i < n) :
    atRow (basket k n f) i = sigma k (fun j => atRow (f j) i) :=
  let h : Matrix (fun i j => atRow (f j) i) :=
    fun i j => ((FnV.fixed v).call j).look i
  look_tab (Matrix.total h k) l

end Tensor

end Directed
