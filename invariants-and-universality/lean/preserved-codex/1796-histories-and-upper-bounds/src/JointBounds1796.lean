import HostClasses1796
import PositiveAndLists1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU1796.Ground

def RealBounds (M : ZFCModel.{0}) :=
  ∃ s : ScalarSystem M, ∃ S A f m L half two T U,
    Fractions M s.Q ∧ M.AtMost s.R M.K ∧ M.AtMost S M.K ∧ RealLine s S f m L ∧
    FieldLaws M S f m (M.ordered M.empty s.Q) (M.ordered M.empty s.w) ∧
    OrderedLaws M S f m L (M.ordered M.empty s.Q) ∧ SupremumProperty M S L ∧
    AbsoluteGraph s S f L A ∧ M.mem half S ∧ M.mem two S ∧
    joinVal M f half half = M.ordered M.empty s.w ∧
    joinVal M f (M.ordered M.empty s.w) (M.ordered M.empty s.w) = two ∧
    RowPowers M s.Q T U ∧
    ∀ p, M.mem p S → M.atPair L two p → p ≠ two →
      ∃ P, p = M.ordered M.empty (M.app A p) ∧
        Exponent M s.Q s.R T U (M.app A p) s.f P ∧
        (∃ Y, M.AtMost Y (M.power M.K) ∧ BanachList s S A f m P half Y ∧
          LinearList s S A f m P half Y) ∧ LinearReduction s S A f m P half

theorem real_bounds {M : ZFCModel.{0}} (cp : M.CountablePower M.K) (b : BanachLists M) :
    RealBounds M := by
  obtain ⟨s,S,A,f,m,L,a,t,T,U,q,j,k,o,h,r,c,u,w,v,e,g,z,l⟩ := b
  refine ⟨s,S,A,f,m,L,a,t,T,U,q,j,k,o,h,r,c,u,w,v,e,g,z,?_⟩
  intro p hp y d
  obtain ⟨P,i,n,Y,b,h⟩ := l _ hp y d
  exact ⟨P,i,n,⟨Y,b,h,h.linear⟩,linear_reduction cp s _ _ _ _ _ _⟩

/-- Positive assertions in the ground, all upper bounds in its actual
    extension and the simultaneous additive interpretation of arbitrary
    real subspace lists. No omitted guest is asserted. -/
theorem joint_bounds_17_9_6 (h : IU16410.ConZFC) :
    ∃ E : CohenExtension.{0}, GroundAndUpper E ∧ RealBounds E.extension := by
  obtain ⟨E,g⟩ := positive_and_extension_upper h
  have d := g
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,c,_,_,b⟩ := d
  exact ⟨E,g,real_bounds (continuum_power E.extension c) b⟩

end IU1796.History
