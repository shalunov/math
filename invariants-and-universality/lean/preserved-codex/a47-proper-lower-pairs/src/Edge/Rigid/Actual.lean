import Edge.Rigid.Rows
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
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {B : Real M} {u v : Fn M}

def entry (B : Real M) (u v : Fn M) (k x y : N M) :=
  (tables (letters M) B).product (cp k (cp (Directed.past u v k) (cp x y)))

theorem row_op (B : Real M) (u v : Fn M) (k : N M) :
    entry B u v k = (Alt.tower M).operate k
      (switch (letters M).project B k (Directed.past u v k)) := by
  funext x y
  unfold entry
  simp only [tables]
  rw [route_at]
  exact Tower.program_at _ _ _ _ _

/-- No additive quotient at any digit of an actual inactive row,
including auxiliary positions and the unused singleton positions. -/
theorem actual_row (a : Inside u) (b : Inside v) (h : t ≤ 1)
    (z : Directed.ask (triple (letters M).project B u v) n ≠ t) (k : N M) :
    Row ((letters M).size k) ((design M).prime (cp n t)) (entry B u v k) := by
  rw [prime_table,row_op]
  change Row (Letter.size k) _ _
  unfold Tower.operate Letter.size
  by_cases p : hi k = 0
  · simp only [ite_eq_left p]
    by_cases m : hi (Directed.Product.row k) ≤ 1
    · simp only [ite_eq_left m]
      by_cases y : switch (letters M).project B k (Directed.past u v k) = 0
      · simp only [ite_eq_left y];exact minus_row _ (seq_prime _).1
      simp only [ite_eq_right y]
      have d : Directed.Product.row k ≠ cp n t := by
        intro g
        have w := saved_cell k p
        rw [g] at w
        have s := switch_main (letters M).projectPC a b B n t (hi (lo k)) h
        dsimp only at s
        rw [w,ite_eq_right z] at s
        exact y s
      have E : order (sequence (Directed.Product.row k)) =
          times (sequence (Directed.Product.row k)) (Tower.width (Directed.Product.row k)) :=
        (size_cell m 0).symm.trans (Tower.size_prod m 0)
      rw [E]
      exact plus_row _ d
    simp only [ite_eq_right m]
    refine ⟨next _,trivialLatin M,fun _ _ _ => rfl,?_⟩
    intro f c i e
    have l : i = 0 := anti (ltS.mp e) (zle _)
    subst i
    exact c.unit e rfl
  simp only [ite_eq_right p]
  exact minus_row _ (five_gt _)

theorem entry_inside (B : Real M) (u v : Fn M) (k : N M) {r₁ : Γ → N M}
    (a : Num A p) (b : Num A r₁) :
    Num A (fun z => entry B u v k (p z) (r₁ z)) :=
  (FnV.fixed (tables (letters M) B).productPC.1).call
    ((Num.const k).cp ((Num.const (Directed.past u v k)).cp (a.cp b)))

end Edge.Rigid
