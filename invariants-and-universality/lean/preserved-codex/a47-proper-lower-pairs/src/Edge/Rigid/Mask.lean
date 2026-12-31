import Edge.Rigid.Project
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

theorem pow_next (n : N M) : pow (S n) = plus (pow n) (pow n) := stretch_s 1 n

theorem project_left (a : Inside f) (q : N M) (l : r < pow n) :
    projection q r f (S n) = projection q r f n := by
  have t : ¬pick r n := by
    rw [pick,off_id (tll l (by rw [pow_next];exact leP _ _))]
    exact fun p => nlt p l
  rw [project_step a,ite_eq_right t]

theorem project_right (a : Inside f) (q : N M) (l : r < pow n) :
    projection q (plus (pow n) r) f (S n) = cyc q (projection q r f n) (f n) := by
  have t : pick (plus (pow n) r) n := by
    rw [pick,pow_next,off_id (strictR _ l)]
    exact leP _ _
  rw [project_step a,ite_eq_left t,project_period a]

variable {g h : Fn M}

theorem four {a b c d : N M} (u : a < q) (v : b < q) (w : c < q) (p : d < q) :
    cyc q (cyc q a b) (cyc q c d) = cyc q (cyc q a c) (cyc q b d) := by
  rw [cyc_assoc u v (cyc_spec w p).1,←cyc_assoc v w p,cyc_comm q b c,
    cyc_assoc w v p,cyc_assoc u w (cyc_spec v p).1]

theorem projection_add (a : Inside f) (b : Inside g) (c : Inside h) (p : 0 < q)
    (u : ∀ j, j < n → f j < q) (v : ∀ j, j < n → g j < q)
    (s : ∀ j, j < n → cyc q (f j) (g j) = h j) (r : N M) :
    cyc q (projection q r f n) (projection q r g n) = projection q r h n := by
  apply D.ind (r:=fun j => j ≤ n →
    cyc q (projection q r f j) (projection q r g j) = projection q r h j) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp
      ((cycD q (projectD q (Num.const _) (FnV.fixed a) j)
        (projectD q (Num.const _) (FnV.fixed b) j)).eq (projectD q (Num.const _) (FnV.fixed c) j))
  · intro _
    rw [project_zero a,project_zero b,project_zero c,cyc_zero p]
  intro j ih t
  have T := Sle.mp t
  have y := ih (.inr T)
  rw [project_step a,project_step b,project_step c]
  split
  · rw [four (project_range a p (fun i l => u _ (tll l (.inr T))) r) (u _ T)
      (project_range b p (fun i l => v _ (tll l (.inr T))) r) (v _ T),y,s _ T]
  exact y

def separated (q n : N M) (f g : Fn M) (r : N M) :=
  miss (projection q r f n) (projection q r g n)

theorem separated_in (a : Inside f) (b : Inside g) (q n : N M) :
    Inside (separated q n f g) :=
  let i := Num.norm (V.root M)
  graph_exists (missD (projectD q i (FnV.fixed a) (Num.const _))
    (projectD q i (FnV.fixed b) (Num.const _)))

end Edge.Rigid
