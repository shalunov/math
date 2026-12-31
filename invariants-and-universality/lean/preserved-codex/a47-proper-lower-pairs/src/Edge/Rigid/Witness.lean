import Edge.Rigid.Finite
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

variable {K : N M → N M → N M}

theorem mat_mono (a : Matrix F) (b : Matrix G)
    (p : ∀ x y, x < n → y < n → F x y ≤ G x y) : totalMat n n F ≤ totalMat n n G :=
  sigma_mono (a.total _) (b.total _) fun i l => sigma_mono (a.row _) (b.row _) (p i · l ·)

theorem code_in (a : Matrix F) (q m s : N M) : Inside (codeAt q m F s) :=
  Matrix.row (f:=codeAt q m F) (code_matrix a q m) s

theorem project_fit (a : Matrix F) (u : Fits n m q F) (p : 0 < q)
    (s x : N M) (l : x < n) : codeAt q m F s x < q :=
  project_range (a.row _) p (u _ l) s

theorem actual_collision (l : k ≤ m) (w : volume (letters M) m = volume (letters M) k*d)
    (p : n ≤ k) (h : t ≤ 1) (z : mismatch B n t i (draws R) (draws Z))
    (j r : N M) (a : Matrix F) (b : Matrix G) (c : Matrix H) (e : Matrix K)
    (u : Fits d r ((design M).prime (cp n t)) F) (v : Fits d r ((design M).prime (cp n t)) G)
    (g : Fits d r ((design M).prime (cp n t)) H)
    (y : Fault (channel B n t i j k m d (rankAt k R) (rankAt k Z))
      F G H d r ((design M).prime (cp n t)) K) :
    totalMat d d (unequal r H) ≤ 2*(loss ((design M).prime (cp n t))*totalMat d d K) := by
  let q := (design M).prime (cp n t)
  let T := channel B n t i j k m d (rankAt k R) (rankAt k Z)
  have d₀ : 0 < d := by
    apply (zle _).resolve_left
    intro a
    have t := volume_pos (letters M) m
    rw [w,←a,←mul_eq,times_comm,times0] at t
    exact ir _ t
  have q₀ : 0 < q := by
    unfold q
    rw [prime_table]
    exact llt (zle _) (seq_prime _).1
  have o : Matrix T := channel_matrix _ _ _ _ _ _ _ _ _ _
  have s := (aligned_cell l w p z j).marginal
  apply mask_bound c q₀ g
  intro x
  have A := code_in a q r x
  have D := code_in b q r x
  have C := code_in c q r x
  have U := project_fit a u q₀ x
  have V := project_fit b v q₀ x
  have W := project_fit c g q₀ x
  have J := actual_tree l w p h z j (tab_matrix A) (tab_matrix D) C W
  apply ll (scalar_bound o s A D C U V W d₀ J)
  exact Energy.left_mono _ (mat_mono (errors_in o A D C q) e
    (fun _ _ h₀ h₁ => error_bounded a b c q₀ u g y x h₀ h₁))

theorem one_cluster (a : Matrix H) (p : 0 < d) (r : N M) :
    ∃ y, y < d ∧ d*sigma d (unequal r H y) ≤ totalMat d d (unequal r H) :=
  low_average (Matrix.total (f:=unequal r H) (unequal_in a r) d) p

end Edge.Rigid
