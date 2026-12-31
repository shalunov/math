import Edge.Rigid.Branch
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

def display (B : Real M) (u v : Fn M) (i j k x y : N M) :=
  spinDigit u k j (entry B u v k x (spinDigit u k i y))

theorem display_matrix (B : Real M) (u v : Fn M) (i j k : N M) :
    Matrix (display B u v i j k) :=
  fun x y => (FnV.fixed (spin_in u k j)).call
    (entry_inside B u v k x ((FnV.fixed (spin_in u k i)).call y))

theorem spin_lt (u : Fn M) (k i : N M) (a : x < (letters M).size k) :
    spinDigit u k i x < (letters M).size k :=
  turn_bound (letters M) u (fun _ => x) i k a

theorem spin_sq (u : Fn M) (k i x : N M) :
    spinDigit u k i (spinDigit u k i x) = x := turnAt_cancel _ _ _ _ _

theorem display_latin (B : Real M) (u v : Fn M) (i j k : N M) :
    Latin ((letters M).size k) (display B u v i j k) := by
  have a := (Alt.tower M).program_latin k _ (switch_range (letters M).project B k (Directed.past u v k))
  have e : Latin ((letters M).size k) (entry B u v k) := by
    rw [row_op,← show atRow (Alt.tower M).program k (switch (letters M).project B k (Directed.past u v k)) =
      (Alt.tower M).operate k (switch (letters M).project B k (Directed.past u v k)) from
      funext fun x => funext (Tower.program_at _ _ _ x)]
    exact a
  constructor
  · intro x y p w
    exact spin_lt u _ j (e.closed p (spin_lt u _ i w))
  intro x y x' y' p w l r z t
  have g := congrArg (spinDigit u k j) t
  unfold display at g
  rw [spin_sq,spin_sq] at g
  obtain ⟨d,b⟩ := e.cancel p (spin_lt u _ i w) l (spin_lt u _ i r)
    (z.imp_right (congrArg _)) g
  exact ⟨d,by rw [←spin_sq u k i y,b,spin_sq]⟩

theorem present_sum (u : Fn M) (a : Matrix F) (k i : N M) :
    meanSum ((letters M).size k) (present u k i F) = meanSum ((letters M).size k) F :=
  funext fun j => spin_sum u k i (col a j)

theorem present_raw (u : Fn M) (a : Matrix F) (k i q : N M) :
    raw ((letters M).size k) q (present u k i F) = raw ((letters M).size k) q F := by
  have d : Matrix (fun x j => F x j * F x j) := fun x j => timesD (a x j) (a x j)
  exact spin_sum u k i (d.total q)

theorem display_gap (B : Real M) (u v : Fn M) (a : Matrix F) (b : Matrix G) (k i j q x y : N M) :
    rawGap ((letters M).size k) q (present u k i F) (move (entry B u v k) q x y (present u k j G)) =
      rawGap ((letters M).size k) q F (move (display B u v i j k) q x y G) := by
  let f := fun l => gap q (F l) (move (display B u v i j k) q x y G l)
  have m : Matrix (move (display B u v i j k) q x y G) :=
    moving (display_matrix _ _ _ _ _ _) b _ _ _
  have d : Matrix (fun l t => squareGap (F l t) (move (display B u v i j k) q x y G l t)) :=
    fun l t => squareGapD (a l t) (m l t)
  have t : Inside f := d.total q
  refine Eq.trans ?_ (spin_sum u k i t)
  apply congrArg (sigma _)
  funext l
  change gap q (F (spinDigit u k i l)) _ = gap q _ _
  apply congrArg (gap q (F (spinDigit u k i l)))
  funext j₀
  simp only [move,display,present,spin_sq]

theorem display_branch
    (a : Inside u) (b : Inside v) (h : t ≤ 1)
    (z : Directed.ask (triple (letters M).project B u v) n ≠ t)
    (i j k : N M) (l : Matrix F) (r : Matrix G) (s : Matrix H)
    (y : ∀ x, x < (letters M).size k → ∀ w, w < d → H x w < (design M).prime (cp n t)) :
    let N₀ := (letters M).size k
    let q := (design M).prime (cp n t)
    (N₀*d)*(N₀*raw N₀ q G)+factor q*topCost N₀ q d F G H ≤
      factor q*(N₀*nodeCost N₀ q d (display B u v i j k) F G H)+(N₀*d)*base2 N₀ q G := by
  have o := concrete_branch a b h z i j k l r s y
  simp only [nodeCost,topCost,base2,present_raw u r,present_sum u l,present_sum u r,
    display_gap B u v l r] at o
  exact o

end Edge.Rigid
