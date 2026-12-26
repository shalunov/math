import IUBadForestPair
import IUGameParam
import IUGHASI

/-!
The fixed witness for Appendix A.1.1. Its labelled shift graph is the
degree-three instance of Brandt et al. Theorem 0.4. The implication
from finite Borel asymptotic dimension to three-colourability uses
CJMST Theorem 4.8(a) and the forest case of Theorem 8.1.
-/

namespace IUA11.Shift

theorem monochromatic_shift (c : Vertex → I) (mc : Measurable c) :
    ∃ (i : I) (f : Vertex), c f = i ∧ c (shift i f) = i :=
  conflict mc fun i => Game.bob_baire (measurable_payoff mc i)

theorem no_three_colour :
    ¬∃ c : Vertex → Fin 3, Measurable c ∧ ∀ ⦃x y⦄, graph.Adj x y → c x ≠ c y := by
  rintro ⟨c,mc,proper⟩
  obtain ⟨i,f,e,h⟩ := monochromatic_shift c mc
  exact proper (x := f) (y := shift i f) ⟨i,rfl⟩ (e.trans h.symm)

theorem bad : ¬∃ d, Dim graph d := by
  rintro ⟨_,h⟩
  obtain ⟨S,ms,cov,fin⟩ := dimASI measurable_adj h 4 (by decide)
  apply no_three_colour
  apply forest_three_color measurable_adj acyclic S ms _ fin
  intro x
  obtain ⟨b,hb⟩ := cov x
  cases b with
  | false => exact .inl hb
  | true => exact .inr hb

theorem fixed_forest :
    graph.IsAcyclic ∧ graph.IsRegularOfDegree 3 ∧ GH.Borels graph exhaustion ∧
    (∀ v, (graph.neighborSet v).ncard ≤ 3) ∧ ¬∃ d, Dim graph d :=
  ⟨acyclic,regular,borels,degree_bound,bad⟩

#print axioms fixed_forest
#print axioms no_three_colour
#print axioms uncountable

end IUA11.Shift

