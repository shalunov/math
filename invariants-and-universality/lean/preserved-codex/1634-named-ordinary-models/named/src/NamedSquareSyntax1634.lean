import PlainNameDiagonal1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {N Y T D : ZFSet.{u}} (U : Space N)

/-- Bounded output quantifiers are legitimate because the guest, decoder,
and both labels have already been checked to be functions. -/
def SquareFormula (N Y D : ZFSet.{u}) :=
  ∃ T ∈ N, (∀ z ∈ N, z ∈ T ↔ ∃ x ∈ Y, ∃ y ∈ Y, z = pair x y) ∧
    IsFunc T Y D ∧ ∀ H ∈ N, IsFunc T Y H → ∃ f ∈ N, ∃ g ∈ N,
      IsFunc Y Y f ∧ IsFunc Y Y g ∧
      ∀ x ∈ Y, ∀ y ∈ Y, ∀ u ∈ Y, ∀ v ∈ Y, pair x u ∈ f → pair y v ∈ g →
        ∀ z ∈ Y, pair (pair x y) z ∈ H ↔ pair (pair u v) z ∈ D

include U in
theorem square_formula_iff (ym : Y ∈ N) (dm : D ∈ N) :
    SquareFormula N Y D ↔ UniversalSquare N Y D := by
  have tm := U.prod ym ym
  constructor
  · rintro ⟨T,m,e,f,h⟩
    have te : T = prod Y Y := ZFSet.ext fun z =>
      ⟨fun k => mem_prod.mpr ((e z (U.down m k)).mp k),
       fun k => (e z (U.down tm k)).mpr (mem_prod.mp k)⟩
    subst T
    refine ⟨dm,f,?_⟩
    intro H hm j
    obtain ⟨L,l,R,r,a,b,t⟩ := h H hm j
    refine ⟨L,l,R,r,a,b,?_⟩
    intro x i y k u v p q z
    have s := t x i y k u (pair_mem_prod.mp (a.1 p)).2 v (pair_mem_prod.mp (b.1 q)).2 p q
    exact ⟨fun d => (s z (pair_mem_prod.mp (j.1 d)).2).mp d,
      fun d => (s z (pair_mem_prod.mp (f.1 d)).2).mpr d⟩
  rintro ⟨_,f,h⟩
  refine ⟨_,tm,fun _ _ => mem_prod,f,?_⟩
  intro H hm j
  obtain ⟨L,l,R,r,a,b,t⟩ := h H hm j
  exact ⟨L,l,R,r,a,b,fun x i y k u _ v _ p q z _ => t x i y k u v p q z⟩

def host_formula (N : ZFSet.{u}) (w : Nat → ZFSet.{u}) (D : ZFSet.{u}) :=
  SquareFormula N (w 0) D

set_option maxHeartbeats 5700000 in
def host_test {w : Nat → ZFSet.{u}} (h : Params N w) :
    Test (root N w) (host_formula N w) := by
  unfold host_formula SquareFormula
  uniform_def U h

set_option maxHeartbeats 4000000 in
theorem host_test_code {M' : ZFSet.{u}} (V : Space M') {w v : Nat → ZFSet.{u}}
    (h : Params N w) (k : Params M' v) :
    (host_test U h).code = (host_test V k).code := rfl

end IU1634.Internal
