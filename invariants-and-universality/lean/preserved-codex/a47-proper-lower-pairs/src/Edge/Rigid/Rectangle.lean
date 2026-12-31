import Edge.Rigid.Grid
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

open Directed.Design
open RR.Internal.Reading
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic)
variable {X Y E O L : Real M} {α : Fn M}
variable {x₀ y₀ z₀ : Γ → Real M}
set_option maxHeartbeats 300000

variable {c₀ h : N M}

theorem low_pair (a : Matrix F) (v : 0 < n) :
    ∃ x y, x < n ∧ y < n ∧ n*(n*F x y) ≤ totalMat n n F := by
  obtain ⟨x,g,h⟩ := low_average (a.total n) v
  obtain ⟨y,u,w⟩ := low_average (a.row x) v
  exact ⟨x,y,g,u,ll (mul_lle _ w) h⟩

theorem nonempty_mat (a : Matrix F) (v : 0 < n) (b : totalMat n n F < n*n) :
    ∃ x y, x < n ∧ y < n ∧ F x y = 0 := by
  obtain ⟨x,y,g,u,w⟩ := low_pair a v
  refine ⟨x,y,g,u,((zle _).resolve_right ?_).symm⟩
  intro l
  have t := mul_lle n (mul_lle n (Sle.mpr l))
  change n*(n*1) ≤ _ at t
  rw [←mul_eq n 1,times_one] at t
  exact nlt (ll t w) b

theorem budget_small (u : 0 < d)
    (v : pow (8*(2*q+1))*z ≤ 4*(d*d)) : 2*(2*(q*z)+z) < d*d := by
  rcases zle z with h|h
  · rw [←h,show 2*(2*(q*0)+0) = 0 by grind only]
    exact mul_pos u u
  have g := tll (mul_rlt (Cubical.depth_large _) h) v
  apply (total _ _).resolve_left
  intro b
  exact nlt (ll (mul_lle 4 b) (.inl (by grind only))) g

theorem pack_grid (a : Matrix F) (n d P Q : N M) :
    totalMat (n*d) (n*d) (fun x y => F (Letter.pack (n*d) P x) (Letter.pack (n*d) Q y))
      = totalMat n n (fun x y => block2 d F (Letter.pack n P x) (Letter.pack n Q y)) := by
  let G := fun x y => F (Letter.pack (n*d) P x) (Letter.pack (n*d) Q y)
  have u : Matrix G := fun x y =>
    a (packD _ (Num.const _) x) (packD _ (Num.const _) y)
  rw [total_pack u]
  simp only [block2,G,reassoc]
  rfl

open Directed
namespace Task
variable (T : Task M)

def precision := 8*(2*loss T.prime+1)

theorem dense_rect (p : Thin (T.failure X h r s) (plus T.precision (ev h)))
    (w : volume (letters M) m = volume (letters M) k*d)
    (v : volume (letters M) k = pow h*c₀) (u : 0 < c₀) (t : 0 < d) :
    ∃ P Q, P < volume (letters M) k ∧ Q < volume (letters M) k ∧
      let z := totalMat d d (T.holes r s m d P Q)
      2*(2*(loss T.prime*z)+z) < d*d := by
  have w₀ : volume (letters M) m = pow h*(c₀*d) := by rw [w,v];grind only
  let G := T.gap r s m
  let A := Cubical.rank (fstTape X) h
  let B := Cubical.rank (sndTape X) h
  have g := T.tiny p w₀
  unfold holes at g
  rw [pack_grid (T.gap_matrix r s m)] at g
  have e : Matrix (fun x y => block2 d G (Letter.pack c₀ A x) (Letter.pack c₀ B y)) :=
    fun x y => block2_matrix (T.gap_matrix r s m) d (packD _ (Num.const _) x) (packD _ (Num.const _) y)
  obtain ⟨x,y,a,b,f⟩ := low_pair (F:=fun x y => block2 d G (Letter.pack c₀ A x) (Letter.pack c₀ B y)) e u
  refine ⟨_,_,(rank_strip (fstTape X) v).bound x a,(rank_strip (sndTape X) v).bound y b,?_⟩
  apply budget_small t
  apply cancel_factor u
  apply cancel_factor u
  apply ll _ (ll (mul_lle (pow T.precision) f) (ll g _))
  · exact .inl (by unfold precision addressAt block2 holes G A B;grind only)
  exact .inl (by grind only)
end Task
end Edge.Rigid
