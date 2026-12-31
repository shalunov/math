import Edge.Rigid.Claim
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

theorem first_level (B : Real M) (n t i j m : N M) : Claim B n t i j m 0 := by
  intro k d P Q e r W c
  rw [p0] at e
  subst k
  have z : d = 1 := unique_mul (volume_pos (letters M) m) (r.symm.trans (times_one _).symm)
  subst d
  exact at_leaf (array_inside W) (c 0 0 (next _) (next _)).1 _

theorem advance (h : t ≤ 1) (ih : Claim B n t i j m l) : Claim B n t i j m (S l) := by
  intro k b P Q e r W c
  rw [ps,←sp] at e
  have v : k < m := Sle.mp (ll (leP _ _) (.inl e))
  obtain ⟨d,p,w⟩ := suffix_count (letters M) (Sle.mpr v)
  have z : b = (letters M).size k*d := by
    apply unique_mul (volume_pos (letters M) k)
    rw [←r,w,volume_step,mul_eq];grind only
  subst b
  obtain ⟨u,v',a,g,f,t₀,y⟩ := c.descend v w p
  intro U V H s
  have M₀ : Matrix (array M W) := array_inside W
  apply inherit_actual a g h f i j k (array_inside U) (array_inside V) M₀ (val_inside H) s t₀
  intro x r l₁ l₂
  have z := ih.run e w (sub_matrix M₀ d x r) (y x r l₁ l₂)
  apply z.run (child_matrix (array_inside U) d r)
    (child_matrix (array_inside V) d (display B u v' i j k x r))
    (Matrix.row (f:=blockFn d (val M H)) (block_matrix (val_inside H) d) x)
  exact fun _ a => s _ (packed l₁ a)

/-- Independent-label error estimate on any internal mixed-radix
rectangle for the concrete chart. Arbitrary model depth, arbitrary
fixed tested inactive prime, arbitrary tables of dependent shifts. -/
theorem rectangle (h : t ≤ 1) (l : k ≤ m)
    (w : volume (letters M) m = volume (letters M) k*d)
    (r : Matrix T) (c : Aligned B n t i j k m d P Q T)
    (a : Matrix F) (b : Matrix G) (s : Inside f)
    (p : ∀ x, x < d → f x < (design M).prime (cp n t)) :
    Outcome d ((design M).prime (cp n t)) F G T f := by
  obtain ⟨z,e⟩ := apart l
  have v := D.ind (r:=Claim B n t i j m) (claimD B n t i j m (Num.norm (V.root M)))
    (first_level B n t i j m) (fun _ => advance h) z
  exact (v.run e.symm w r c).run a b s p

end Edge.Rigid
