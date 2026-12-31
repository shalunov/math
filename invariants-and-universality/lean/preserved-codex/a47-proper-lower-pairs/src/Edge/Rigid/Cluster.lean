import Edge.Rigid.Rectangle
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

variable {K : N M → Fn M} {w₀ : N M}

def cohort (d r : N M) (H K : N M → Fn M) (i x : N M) :=
  if SamePrefix r (H i) (H x) ∧ (∃ y, y < d ∧ K x y = 0) then (1 : N M) else 0

theorem cohort_inside (a : Matrix H) (b : Matrix K) (d r i : N M) :
    Inside (cohort d r H K i) := by
  apply graph_exists
  let x := Num.norm (V.root M)
  let j := Num.norm (V.last (base M))
  apply Num.cond _ (Num.const _) (Num.const _)
  apply D.and
  · exact D.allN ((j.lt (Num.const _)).imp ((a (Num.const i) j).eq (a x.up j)))
  exact D.exN ((j.lt (Num.const _)).and ((b x.up j).eq (Num.const _)))

theorem cohort_bound (d r : N M) (H K : N M → Fn M) (i x : N M) :
    cohort d r H K i x ≤ 1 := by
  unfold cohort;split
  · exact refl _
  exact zle _

theorem cohort_read (z : 0 < cohort d r H K i x) :
    SamePrefix r (H i) (H x) ∧ (∃ y, y < d ∧ K x y = 0) := by
  apply Classical.byContradiction
  intro u
  rw [cohort,ite_eq_right u] at z
  exact ir _ z

theorem cohort_cover (a : Matrix H) (b : Matrix K) (d r i : N M) :
    d*d ≤ d*sigma d (cohort d r H K i)+d*sigma d (unequal r H i)+totalMat d d K := by
  let A := cohort d r H K i
  let B := unequal r H i
  have u := cohort_inside a b d r i
  have v : Inside B := Matrix.row (f:=unequal r H) (unequal_in a r) i
  have e : Inside (fun x => d*A x + d*B x + sigma d (K x)) :=
    add_in (add_in (fnProd (inside_const _) u) (fnProd (inside_const _) v)) (b.total _)
  have g : sigma d (fun _ => d) ≤ sigma d (fun x => d*A x + d*B x + sigma d (K x)) := by
    apply sigma_mono (inside_const _) e
    intro x _
    by_cases l : SamePrefix r (H i) (H x)
    · by_cases m : ∃ y, y < d ∧ K x y = 0
      · have p : A x = 1 := ite_eq_left ⟨l,m⟩
        rw [p,←mul_eq d 1,times_one]
        exact ll (leP _ _) (leP _ _)
      have t := sigma_mono (inside_const 1) (b.row x) (n:=d) (fun y p =>
        Sle.mpr ((zle _).resolve_left (fun q => m ⟨y,p,q.symm⟩)))
      rw [sum_const,←mul_eq,times_one] at t
      exact ll t (leQ _ _)
    have p : B x = 1 := ite_eq_right l
    rw [p,←mul_eq d 1,times_one]
    exact ll (leQ _ _) (leP _ _)
  rw [sum_const,sum_add (add_in (fnProd (inside_const _) u)
    (fnProd (inside_const _) v)) (b.total _),sum_add (fnProd (inside_const _) u)
      (fnProd (inside_const _) v),sum_lmul _ u,sum_lmul _ v] at g
  exact g

theorem cluster_large (a : Matrix H) (b : Matrix K)
    (p : d*sigma d (unequal r H i) ≤ 2*(q*totalMat d d K))
    (v : 2*(2*(q*totalMat d d K) + totalMat d d K) < d*d) :
    d < 2*sigma d (cohort d r H K i) := by
  apply (total _ _).resolve_left
  intro t
  have e := ll (cohort_cover a b d r i) (add_bound (add_bound (refl _) p) (refl _))
  apply nlt _ v
  apply drop_add (a:=d*d)
  rw [plus_eq, plus_eq]
  exact ll (.inl (by grind only))
    (ll (mul_lle 2 e) (ll (.inl (by grind only))
      (add_bound (mul_lle d t) (refl _))))

end Edge.Rigid
