import Edge.Rigid.Price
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

variable {u v : Fn M} {B : Real M}

def spinDigit (u : Fn M) (k i : N M) :=
  turnAt (letters M).project k (Directed.past u u k) i

theorem spin_in (u : Fn M) (k i : N M) : Inside (spinDigit u k i) :=
  (turnAtPC (o:=Null M) (letters M).projectPC (kon _) (kon _) (kon _) ident).1

theorem spin_sum (u : Fn M) (k i : N M) (d : Inside f) :
    sigma ((letters M).size k) (fun x => f (spinDigit u k i x)) = sigma ((letters M).size k) f := by
  have h (x) (l : x < (letters M).size k) : spinDigit u k i x < (letters M).size k :=
    turn_bound (letters M) u (fun _ => x) i k l
  apply rearrange (spin_in _ _ _) d h
  · intro x y _ _ e
    have g := congrArg (spinDigit u k i) e
    unfold spinDigit at g
    rwa [turnAt_cancel,turnAt_cancel] at g
  exact fun x l => ⟨_,h _ l, turnAt_cancel _ _ _ _ _⟩

def present (u : Fn M) (k i : N M) (F : N M → N M → N M) :=
  fun x j => F (spinDigit u k i x) j

theorem present_in (a : Matrix F) (u : Fn M) (k i : N M) : Matrix (present u k i F) :=
  fun x y => a ((FnV.fixed (spin_in u k i)).call x) y

theorem present_center (u : Fn M) (a : Matrix G) (c : Center ((letters M).size k) q G) (i : N M) :
    Center ((letters M).size k) q (present u k i G) := by
  intro j h
  let x := a (Num.norm (V.root M)) (Num.const j)
  exact (spin_sum u k i (f:=fun y => lo (G y j)) (graph_exists x.lo)).trans
    ((c j h).trans (spin_sum u k i (f:=fun y => hi (G y j)) (graph_exists x.hi)).symm)

theorem present_energy (u : Fn M) (a : Matrix G) (k i q : N M) :
    energy ((letters M).size k) q (present u k i G) = energy ((letters M).size k) q G := by
  have d : Matrix (fun x j => sqLen (G x j)) := fun x j => lenD (a x j)
  exact spin_sum u k i (d.total q)

/-- The tested modulus is the actual prime in the concrete design, and the
cost evaluates the actual product and both actual presentation changes. -/
theorem actual_price (a : Inside u) (b : Inside v) (h : t ≤ 1)
    (z : Directed.ask (triple (letters M).project B u v) n ≠ t)
    (i j k : N M) (l : Matrix F) (r : Matrix G) (d : Inside f)
    (y : ∀ x, x < (letters M).size k → f x < (design M).prime (cp n t))
    (c : Center ((letters M).size k) ((design M).prime (cp n t)) G) :
    let N₀ := (letters M).size k
    let q := (design M).prime (cp n t)
    N₀ * energy N₀ q G ≤ factor q *
      bill N₀ q (entry B u v k) (present u k i F) (present u k j G) f := by
  have m : Matrix (entry B u v k) := entry_inside B u v k
  have p : Prime ((design M).prime (cp n t)) := by rw [prime_table];exact seq_prime _
  have e := contraction (actual_row a b h z k) m p (present_in l u k i)
    (present_in r u k j) d y (present_center u r c j)
  rw [present_energy u r] at e
  exact e

end Edge.Rigid
