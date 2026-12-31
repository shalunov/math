import Directed.Active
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

/-- Local operations on a varying finite alphabet. h is a code for
the two earlier input prefixes. The division laws hold for every
digit pair in range, independently of the observed tapes. -/
structure Tables (B : Real M) where
  size : Fn M
  product : Fn M
  getLeft : Fn M
  getRight : Fn M
  turn : Fn M
  productPC : Computes (bit B) product
  leftPC : Computes (bit B) getLeft
  rightPC : Computes (bit B) getRight
  turnPC : Computes (bit B) turn
  left : ∀ n h x y, x < size n → y < size n →
    getLeft (cp n (cp h (cp (product (cp n (cp h (cp x y)))) y))) = x
  right : ∀ n h x y, x < size n → y < size n →
    getRight (cp n (cp h (cp x (product (cp n (cp h (cp x y))))))) = y
  bounded : ∀ n h x y, x < size n → y < size n →
    product (cp n (cp h (cp x y))) < size n
  invol : ∀ n h i x, x < size n →
    turn (cp n (cp h (cp i (turn (cp n (cp h (cp i x))))))) = x

/-- The two ordinary translations between a digit sequence and its
binary name. They never use the opposite endpoint. -/
structure Digits (X : Real M) where
  value : Fn M
  lookup : Computes (bit X) value
  encode : Computes value (bit X)

def past (x y : Fn M) (n : N M) := IU823FO.tab n (fun k => cp (x k) (y k))

theorem past_eq (x y : Fn M) (n : N M) :
    IU823FO.tab n (fun k => cp (x k) (y k)) = past x y n := rfl

namespace Design
variable {d : Design M} {s₀ : Seed M}

structure Chart (d : Design M) (s : Seed M) where
  ops : Tables s.base
  r : Digits s.label
  x : Digits s.chart
  y : Digits (d.right s)
  a : ∀ i, Digits (perm s.label s.chart i)
  b : ∀ j, Digits (perm s.label (d.right s) j)
  rb : ∀ k, r.value k < ops.size k
  xb : ∀ k, x.value k < ops.size k
  value : ∀ k, y.value k = ops.product
    (cp k (cp (past r.value x.value k) (cp (r.value k) (x.value k))))
  onLeft : ∀ i k, (a i).value k = ops.turn
    (cp k (cp (past r.value x.value k) (cp i (x.value k))))
  onRight : ∀ j k, (b j).value k = ops.turn
    (cp k (cp (past r.value x.value k) (cp j (y.value k))))

namespace Chart
variable (tab₀ : Chart d s₀)

theorem pairInside : Inside (fun k => cp (tab₀.r.value k) (tab₀.x.value k)) := by
  let n := Num.norm (V.root M)
  exact graph_exists (((FnV.fixed tab₀.r.lookup.1).call n).cp ((FnV.fixed tab₀.x.lookup.1).call n))

theorem undo_left (i k : N M) :
    tab₀.ops.turn (cp k (cp (past tab₀.r.value tab₀.x.value k) (cp i ((tab₀.a i).value k)))) = tab₀.x.value k := by
  rw [tab₀.onLeft,tab₀.ops.invol _ _ _ _ (tab₀.xb k)]

theorem undo_right (j k : N M) :
    tab₀.ops.turn (cp k (cp (past tab₀.r.value tab₀.x.value k) (cp j ((tab₀.b j).value k)))) = tab₀.y.value k := by
  have q : tab₀.y.value k < tab₀.ops.size k := by rw [tab₀.value]; exact tab₀.ops.bounded _ _ _ _ (tab₀.rb k) (tab₀.xb k)
  rw [tab₀.onRight,tab₀.ops.invol _ _ _ _ q]

theorem divide_left (k : N M) :
    tab₀.ops.getLeft (cp k (cp (past tab₀.r.value tab₀.x.value k)
      (cp (tab₀.y.value k) (tab₀.x.value k)))) = tab₀.r.value k := by
  rw [tab₀.value,tab₀.ops.left _ _ _ _ (tab₀.rb k) (tab₀.xb k)]

theorem divide_right (k : N M) :
    tab₀.ops.getRight (cp k (cp (past tab₀.r.value tab₀.x.value k)
      (cp (tab₀.r.value k) (tab₀.y.value k)))) = tab₀.x.value k := by
  rw [tab₀.value,tab₀.ops.right _ _ _ _ (tab₀.rb k) (tab₀.xb k)]

include tab₀

/-- Recover both input tapes from the two different presentations,
one on each side. The model recursion is over digit positions. -/
theorem cross (l : TLe (leftAt s₀ i) U) (u : TLe (d.rightAt s₀ j) U) :
    TLe s₀.label U ∧ TLe s₀.chart U := by
  have base := (join_l _ _).trans l
  have a := Computes.trans ((join_r _ _).trans l) (tab₀.a i).lookup
  have b := Computes.trans ((join_r _ _).trans u) (tab₀.b j).lookup
  have g := Computes.trans base tab₀.ops.turnPC
  have f := Computes.trans base tab₀.ops.leftPC
  let x := g.ap (ident.left.pair (ident.right.pair ((kon i).pair (a.ap ident.left))))
  let y := g.ap (ident.left.pair (ident.right.pair ((kon j).pair (b.ap ident.left))))
  let w := f.ap (ident.left.pair (ident.right.pair (y.pair x)))
  have v : Computes (bit U) (fun k => cp (tab₀.r.value k) (tab₀.x.value k)) := by
    apply Inverse.solve tab₀.pairInside (w.pair x)
    intro k
    simp only [lo_cp,hi_cp,past_eq,tab₀.undo_left,tab₀.undo_right,tab₀.divide_left]
  have e : Computes (bit U) tab₀.r.value := v.left.cong fun _ => lo_cp _ _
  have q : Computes (bit U) tab₀.x.value := v.right.cong fun _ => hi_cp _ _
  exact ⟨e.trans tab₀.r.encode,q.trans tab₀.x.encode⟩

theorem inverse (l : TLe s₀.base U) (u : TLe s₀.label U) (v : TLe (d.right s₀) U) :
    TLe s₀.chart U := by
  have a := Computes.trans u tab₀.r.lookup
  have b := Computes.trans v tab₀.y.lookup
  have g := Computes.trans l tab₀.ops.rightPC
  let x := g.ap (ident.left.pair (ident.right.pair ((a.ap ident.left).pair (b.ap ident.left))))
  have e : Computes (bit U) (fun k => cp (tab₀.r.value k) (tab₀.x.value k)) := by
    apply Inverse.solve tab₀.pairInside ((a.ap ident.left).pair x)
    intro k
    simp only [lo_cp,hi_cp,past_eq,tab₀.divide_right]
  exact (e.right.cong fun _ => hi_cp _ _).trans tab₀.x.encode

end Chart
end Design
end Directed
