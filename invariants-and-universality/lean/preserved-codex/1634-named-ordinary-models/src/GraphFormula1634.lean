import ClosedWords1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

/-- The two labels carry an upper bound and respectively a sequence and a vertex. -/
def MatchesWord (M b W S C L R H p z : ZFSet.{u}) :=
  ∃ u ∈ b, ∃ v ∈ b, p = pair u v ∧ ∃ i ∈ b, ∃ s ∈ S, pair (pair i s) u ∈ L ∧
    ∃ j ∈ b, ∃ y ∈ b, pair (pair j y) v ∈ R ∧ ∃ t ∈ b, TopTag i j t ∧
      ∃ r ∈ M, pair (pair t z) r ∈ C ∧
        ∀ n ∈ W, ∀ x ∈ b, pair n x ∈ s → (pair x y ∈ H ↔ n ∈ r)

def TableEntry (M b W S C L R H zero p z : ZFSet.{u}) :=
  MatchesWord M b W S C L R H p z ∨
    (z = zero ∧ ¬∃ v ∈ b, MatchesWord M b W S C L R H p v)

def GraphFormula (M : ZFSet.{u}) (w : Nat → ZFSet.{u}) (z : ZFSet.{u}) :=
  ∃ p ∈ M, ∃ v ∈ w 0, z = pair p v ∧
    TableEntry M (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) p v

set_option maxHeartbeats 6200000 in
def graph_formula (U : Space M) {w : Nat → ZFSet.{u}} (h : Params M w) :
    Test (root M w) (GraphFormula M w) := by
  unfold GraphFormula TableEntry MatchesWord TopTag Within
  space_def U h
  all_goals exact input.up.up

end IU1634.Internal
