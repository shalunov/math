import Edge.Rigid.Action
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
set_option maxHeartbeats 300000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor

def bill (n q : N M) (op F G : N M → N M → N M) (f : Fn M) :=
  sigma n fun x => cost n q op F G x (f x)

theorem bill_in (m : Matrix op) (a : Matrix F) (b : Matrix G) (d : Inside f) (n q : N M) :
    Inside (fun x => cost n q op F G x (f x)) :=
  let i := Num.norm (V.root M)
  graph_exists (costs m a b n q i ((FnV.fixed d).call i))

theorem low_average (d : Inside f) (p : 0 < n) : ∃ x, x < n ∧ n * f x ≤ sigma n f := by
  let P := fun t => ∃ j, j < n ∧ f j = t
  have g : D (base M) (fun x => P (asN M x)) := by
    let j := Num.norm (V.last (base M))
    exact D.exN ((j.lt (Num.const _)).and (((FnV.fixed d).call j).eq (Num.norm (V.root M)).up))
  obtain ⟨_,⟨x,u,rfl⟩,l⟩ := Machine.least (P:=P) g ⟨f 0,0,p,rfl⟩
  have s := sigma_mono (inside_const (f x)) d (n:=n)
    (fun j t => (total _ _).resolve_right fun h => l _ h ⟨j,t,rfl⟩)
  rw [sum_const] at s
  exact ⟨x,u,s⟩

theorem pair_price (u : Row n q op) (m : Matrix op) (a : Matrix F) (b : Matrix G)
    (d : Inside f) (v : ∀ y, y < n → f y < q) (l : x < n) :
    ∃ i, i < q ∧ n * cost n q op G G x i ≤ 4 * bill n q op F G f := by
  let w := fun y => cost n q op F G y (f y)
  have t : Inside w := bill_in m a b d _ _
  obtain ⟨y,g,h⟩ := low_average (add_in t (fnComp t (m.row x))) u.pos
  rw [sum_add t (fnComp t (m.row x)),by_op u.latin m t l] at h
  obtain ⟨i,c,r⟩ := rotate (v _ g) (v _ (u.latin.closed l g))
  have e := forward_cost u m a b b l g c (v _ g)
  rw [cyc_comm,r] at e
  refine ⟨i,c,ll (Energy.left_mono n e) ?_⟩
  change n*(2*(w y+w (op x y))) ≤ 4*sigma n w
  apply ll _ (ll (Energy.left_mono 2 h) _)
  · exact .inl (by simp only [mul_eq];grind only)
  exact .inl (by simp only [mul_eq];grind only)

/-- The right hand side depends only on the tested prime and the actual
mean cost. No dependence on the order of the digit alphabet. -/
theorem uniform_pair (u : Row n q op) (m : Matrix op) (p : Prime q) (a : Matrix F) (b : Matrix G)
    (d : Inside f) (v : ∀ y, y < n → f y < q) (l : x < n) :
    n * cost n q op G G x 0 ≤ price q (4 * bill n q op F G f) :=
  (action u m b).untwist m u p (fun _ h => pair_price u m a b d v h) l

end Edge.Rigid
