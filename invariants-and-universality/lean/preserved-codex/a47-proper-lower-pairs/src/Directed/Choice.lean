import Directed.Schedule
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

/-- The two local multiplication tables at k. All hypotheses are finite-alphabet
identities or computability of single-digit arithmetic. Auxiliary coordinates
are even-sized. Their multiplication always uses the zero table. -/
structure Arithmetic (M : Model.{u}) where
  size : Fn M
  project : Fn M
  mul : Fn M
  left : Fn M
  right : Fn M
  sizePC : Effective size
  projectPC : Effective project
  mulPC : Effective mul
  leftPC : Effective left
  rightPC : Effective right
  pos : ∀ k, 0 < size k
  even : ∀ k, hi k ≠ 0 → ∃ y, size k = ev y
  closed : ∀ k b x y, b ≤ 1 → x < size k → y < size k →
    mul (cp k (cp b (cp x y))) < size k
  divL : ∀ k b x y, b ≤ 1 → x < size k → y < size k →
    left (cp k (cp b (cp (mul (cp k (cp b (cp x y)))) y))) = x
  divR : ∀ k b x y, b ≤ 1 → x < size k → y < size k →
    right (cp k (cp b (cp x (mul (cp k (cp b (cp x y))))))) = y

/-- Auxiliary and padding letters always use table zero. -/
def switch (π : Fn M) (B : Real M) (k h : N M) : N M :=
  if hi k = 0 then
    if hi (row k) ≤ 1 then
      if answer π B h (lo (row k)) = hi (row k) then 1 else 0
    else 0
  else 0

theorem switch_range (π : Fn M) (B : Real M) (k h : N M) : switch π B k h ≤ 1 := by
  have z : (0 : N M) ≤ 1 := .inr (next _)
  unfold switch
  split
  · split
    · split
      · exact refl _
      exact z
    exact z
  exact z

theorem switch_main (e : Effective π) (a : Inside r₀) (b : Inside x₀)
    (B : Real M) (j t l : N M) (u : t ≤ 1) :
    let k := cell (cp j t) l
    switch π B k (past r₀ x₀ k) = if ask (triple π B r₀ x₀) j = t then 1 else 0 := by
  have w := scheduled e a b B j t l
  simp only [switch,row,cell,hi_cp,lo_cp,ite_true,ite_eq_left u]
  unfold cell at w
  rw [w]

def route (π : Fn M) (B : Real M) (f : Fn M) (z : N M) :=
  f (cp (lo z) (cp (switch π B (lo z) (lo (hi z))) (hi (hi z))))

theorem route_at (π f : Fn M) (B : Real M) (k h v : N M) :
    route π B f (cp k (cp h v)) = f (cp k (cp (switch π B k h) v)) := by
  simp only [route,hi_cp,lo_cp]

theorem routePC (e : Effective π) (a : Effective f) (B : Real M) : Computes (bit B) (route π B f) :=
  let u := @ident M (bit B)
  let t := u.left.left.left
  let q := answerPC e (TLe.refl B) u.right.left t.left
  let b := u.left.right.ifz
    ((Check.le t.right (kon 1)).choose ((Check.eq q t.right).choose (kon 1) (kon 0)) (kon 0)) (kon 0)
  (a _).ap (u.left.pair (b.pair u.right.right))

def react (π : Fn M) (z : N M) :=
  turnAt π (lo z) (lo (hi z)) (lo (hi (hi z))) (hi (hi (hi z)))

theorem react_at (π : Fn M) (k h i x : N M) :
    react π (cp k (cp h (cp i x))) = turnAt π k h i x := by
  simp only [react,hi_cp,lo_cp]

def tables (a : Arithmetic M) (B : Real M) : Tables B where
  size := a.size
  product := route a.project B a.mul
  getLeft := route a.project B a.left
  getRight := route a.project B a.right
  turn := react a.project
  productPC := routePC a.projectPC a.mulPC B
  leftPC := routePC a.projectPC a.leftPC B
  rightPC := routePC a.projectPC a.rightPC B
  turnPC := turnAtPC a.projectPC ident.left ident.right.left ident.right.right.left ident.right.right.right
  left := by
    intro k h x y l m
    rw [route_at,route_at]
    exact a.divL _ _ _ _ (switch_range _ _ _ _) l m
  right := by
    intro k h x y l m
    rw [route_at,route_at]
    exact a.divR _ _ _ _ (switch_range _ _ _ _) l m
  bounded := by
    intro k h x y l m
    rw [route_at]
    exact a.closed _ _ _ _ (switch_range _ _ _ _) l m
  invol := by
    intro k h i x _
    rw [react_at,react_at,turnAt_cancel]

end Product

end Directed
