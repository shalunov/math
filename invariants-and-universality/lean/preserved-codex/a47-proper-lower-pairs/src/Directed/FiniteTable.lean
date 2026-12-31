import Directed.SearchLetter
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


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

namespace Letter
open PrimeRow
variable {u₀ p₀ q₀ h₀ a₀ b₀ c₀ d₀ : N M}

def swapInputs (b : Fn M) (i : N M) :=
  atRow b (lo i) (lo (hi i)) (hi (hi (hi i))) (lo (hi (hi i)))

theorem swapPC (v : Effective b) : Effective (swapInputs b) :=
  fun o => (v o).ap (ident.left.pair
    (ident.right.left.pair (ident.right.right.right.pair ident.right.right.left)))

theorem swap_at (b : Fn M) (i k j l : N M) :
    atRow (swapInputs b) i k j l = atRow b i k l j := by
  simp only [atRow,swapInputs,lo_cp,hi_cp]

theorem swap_latin (u : Latin (a i) (atRow b i k)) :
    Latin (a i) (atRow (swapInputs b) i k) := by
  constructor
  · intro j l h t
    rw [swap_at]
    exact u.closed t h
  intro j l m n h p q v t e
  rw [swap_at,swap_at] at e
  exact (u.cancel p h v q t.symm e).symm

def arithmetic (a b π : Fn M) (h : Effective a) (v : Effective b) (t : Effective π)
    (p : ∀ i, 0 < a i) (e : ∀ i, hi i ≠ 0 → ∃ y, a i = ev y)
    (u : ∀ i k, k ≤ 1 → Latin (a i) (atRow b i k)) : Arithmetic M where
  size := a
  project := π
  mul := b
  left := swapInputs (solve a (swapInputs b))
  right := solve a b
  sizePC := h
  projectPC := t
  mulPC := v
  leftPC := swapPC (solvePC h (swapPC v))
  rightPC := solvePC h v
  pos := p
  even := e
  closed := fun i k _ _ l x y => (u i k l).closed x y
  divL := by
    intro i k j m l x y
    have w := solve_ok h (swapPC v) (swap_latin (u i k l)) y x
    rw [swap_at] at w
    exact (swap_at _ _ _ _ _).trans w
  divR := fun i k _ _ l x y => solve_ok h v (u i k l) x y

/-- One ordinary multiplication table for every alternating alphabet,
with its basic finite permutation laws. -/
structure Tower (M : Model.{u}) where
  mul : Fn M
  machine : Effective mul
  laws : ∀ n, 1 < n → Latin (order n) (fun x y => mul (cp n (cp x y)))

namespace Tower

def product (t : Tower M) (n x y : N M) := t.mul (cp n (cp x y))

theorem productPC (t : Tower M) (h : Computes o a) (u : Computes o b)
    (v : Computes o c) : Computes o (fun i => t.product (a i) (b i) (c i)) :=
  (t.machine o).ap (h.pair (u.pair v))

def combine (t : Tower M) (n : N M) :=
  crossOp n (order (IU823FO.pred n)) (t.product (IU823FO.pred n))

theorem combinePC (t : Tower M) (h : Computes o a) (u : Computes o b)
    (v : Computes o c) : Computes o (fun i => t.combine (a i) (b i) (c i)) :=
  let z := orderPC h.prev
  let x := splitPC z u
  let y := splitPC z v
  (factorPC (cycPC h x.left y.left) z).add (t.productPC h.prev x.right y.right)

theorem combineLatin (t : Tower M) (h : S 1 < n) : Latin (order n) (t.combine n) := by
  rcases casesN n with rfl|⟨m,rfl⟩
  · exact (lt0 _ h).elim
  have v : 1 < m := ss.mp h
  rw [combine,pred_s,order_step v]
  exact cross_latin _ (order_pos v) (t.laws m v)

end Tower
end Letter

end Product

end Directed
