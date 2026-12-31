import Directed.ScalarRows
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}

theorem mulrow_in (n L R : N M) : Inside (fun i => atRow L (n+i)*atRow R (n+i)) :=
  let j := (Num.const n).add (Num.norm (V.root M))
  graph_exists (timesD ((Num.const L).look j) ((Num.const R).look j))

theorem branch_pair (n x y u v r s : N M) :
    pair (n+n) (branch n x y r) (branch n u v s) =
    (x*u+y*v)*pair n r s := by
  let R := branch n x y r
  let S := branch n u v s
  have h := fnProd (row_in R) (row_in S)
  have q := fnProd (row_in r) (row_in s)
  unfold pair
  rw [sum_join h,←mul_eq (x*u+y*v),←plus_eq (x*u),add_times,mul_eq,mul_eq,plus_eq,←sum_lmul _ q,
    ←sum_lmul _ q]
  have a := fnProd (inside_const (x*u)) q
  have b := fnProd (inside_const (y*v)) q
  congr 1
  · refine sigma_eq h a ?_
    intro i l
    dsimp only [R,S]
    rw [fan_left _ _ _ l,fan_left _ _ _ l]
    grind only
  refine sigma_eq (mulrow_in n R S) b ?_
  intro i l
  dsimp only [R,S]
  rw [fan_right _ _ _ l,fan_right _ _ _ l]
  grind only

def seed (M : Model.{u}) := IU823FO.tab 1 (fun _ : N M => 1)

theorem seed_pair (M : Model.{u}) : pair (pow 0) (seed M) (seed M) = 1 := by
  have z : (pow 0 : N M) = 1 := stretch_zero _
  have h := fnProd (row_in (seed M)) (row_in (seed M))
  have t : atRow (seed M) 0 = 1 := look_tab (inside_const _) (next _)
  rw [pair,z]
  change sigma (S 0) _ = _
  rw [sigmaS h,sigma0 h,t,plus_eq]
  grind only

def stem (d k : N M) (a b : Fn M) (i w : N M) := branch (pow i)
  (left d k (a i) (b i)) (right d k (a i) (b i)) w

def vec (d k : N M) (a b : Fn M) (n : N M) := iter (seed M) (stem d k a b) n

theorem stem_step (d k : N M) (u : Inside a) (v : Inside b) : Step (stem d k a b) :=
  fun i w => branchD (stretchD (Num.const _) i)
    (leftD (Num.const _) (Num.const _) ((FnV.fixed u).call i) ((FnV.fixed v).call i))
    (rightD (Num.const _) (Num.const _) ((FnV.fixed u).call i) ((FnV.fixed v).call i)) w

theorem vecD {U V₀ : Γ → Fn M} (d k : N M) (a : FnV A U) (b : FnV A V₀)
    (n : Num A p) : Num A (fun z => vec d k (U z) (V₀ z) (p z)) :=
  let i := (Num.norm (V.last A)).up
  let x := a.up.up.call i
  let y := b.up.up.call i
  Num.iter (s:=fun z => stem d k (U z) (V₀ z)) (Num.const (seed M)) n
    (branchD (stretchD (Num.const _) i) (leftD (Num.const _) (Num.const _) x y)
      (rightD (Num.const _) (Num.const _) x y) (Num.norm (V.last A.up)))

end Tensor

end Directed
