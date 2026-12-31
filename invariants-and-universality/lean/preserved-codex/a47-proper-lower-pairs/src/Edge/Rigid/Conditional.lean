import Edge.Rigid.ActualPrice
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

def expense (n q d : N M) (op F G H : N M → N M → N M) :=
  sigma n (fun x => sigma d (fun t => cost n q op F G x (H x t)))

theorem cost_matrix (m : Matrix op) (a : Matrix F) (b : Matrix G) (h : Matrix H) (n q : N M) :
    Matrix (fun x t => cost n q op F G x (H x t)) :=
  fun x t => costs m a b _ _ x (h x t)

/-- The shift can depend on both the current label and arbitrary
later independent label digits. No conditioning is required on the
unknown input digit of the other tape. -/
theorem conditional (u : Row n q op) (m : Matrix op) (p : Prime q) (a : Matrix F) (b : Matrix G)
    (h : Matrix H) (v : ∀ x, x < n → ∀ t, t < d → H x t < q) (c : Center n q G) :
    d*(n*energy n q G) ≤ factor q * expense n q d op F G H := by
  have y : Matrix (fun x t => cost n q op F G x (H x t)) := cost_matrix m a b h n q
  have y' : Matrix (fun t x => cost n q op F G x (H x t)) := fun t x => y x t
  have r := sigma_mono (inside_const (n*energy n q G))
    (fnProd (inside_const (factor q)) (y'.total n)) (n:=d)
    (fun t w => contraction (f:=fun x => H x t) u m p a b
      (graph_exists (h (Num.norm (V.root M)) (Num.const t))) (fun x l => v _ l _ w) c)
  rw [sum_const,sum_lmul _ (y'.total n),interchange y' d n] at r
  exact r

theorem actual_conditional (a : Inside u) (b : Inside v) (h : t ≤ 1)
    (z : Directed.ask (triple (letters M).project B u v) n ≠ t)
    (i j k : N M) (l : Matrix F) (r : Matrix G) (s : Matrix H)
    (y : ∀ x, x < (letters M).size k → ∀ w, w < d → H x w < (design M).prime (cp n t))
    (c : Center ((letters M).size k) ((design M).prime (cp n t)) G) :
    let N₀ := (letters M).size k
    let q := (design M).prime (cp n t)
    d*(N₀ * energy N₀ q G) ≤ factor q *
      expense N₀ q d (entry B u v k) (present u k i F) (present u k j G) H := by
  have m : Matrix (entry B u v k) := entry_inside B u v k
  have p : Prime ((design M).prime (cp n t)) := by rw [prime_table];exact seq_prime _
  have e := conditional (d:=d) (H:=H) (actual_row a b h z k) m p (present_in l u k i)
    (present_in r u k j) s y (present_center u r c j)
  rw [present_energy u r] at e
  exact e

end Edge.Rigid
