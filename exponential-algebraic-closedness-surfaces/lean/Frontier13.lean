module
public import Slabs13
public import Carrier13
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Path

/-- The restriction of the original parent input to parameter dimensions at least two. -/
def HigherInput : Prop :=
  ∀ k m, 2 ≤ k → 0 < m → ∀ p, 2 ≤ p → p < k →
    Geo.UnitCharts k p (order p (heightExponent k (12*m)))

/-- Only the first surface case of the existing input is used for unary finiteness. -/
theorem unary13 (h : Geo.UnitCharts 3 2 (order 2 (heightExponent 3 (12*1)))) :
    Local.Unary :=
  Uniform.unary_of_two (by unfold order;omega) h

theorem charts13 : ChartInput ↔ HigherInput := by
  constructor
  · exact fun h k m hk hm p hp hpk => h k m hk hm p (by omega) hpk
  intro h k m hk hm p hp hpk
  by_cases h2 : 2 ≤ p
  · exact h k m hk hm p h2 hpk
  have u : Local.Unary := unary13 (h 3 1 (by decide) (by decide) 2 (by decide) (by decide))
  have ep : p = 1 := by omega
  subst p
  exact Uniform.unit_of_unary u (by unfold order;omega)

theorem parent13 (h : HigherInput) : ¬Geo.Parent9 := parent12 (charts13.mpr h)

theorem conditional13 (h : HigherInput) (components : RelativeComponents) (win : StrictGeometry) :
    Target := conditional_of_components (charts13.mpr h) components win
end EAC.ResultI.Count.HP.Path
end
