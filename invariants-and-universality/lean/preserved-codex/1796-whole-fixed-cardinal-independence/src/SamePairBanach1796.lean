import ExactBanach1796
import SamePairGroups1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- Real scalar data and p are quantified *inside each model*. The same
    definition of universal linear host is used on both sides. -/
def RealDecision (M : ZFCModel.{0}) (positive : Bool) :=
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
        (LinearUniversal s S A f m P half ↔ positive = true) ∧
        (if positive then RealUniversal s S A f m P half else LinearExact s S A f m P half)

theorem extension_banach (cp : M.CountablePower M.K) (real : RealBounds M) (neg : Omits M) :
    RealDecision M false := by
  obtain ⟨s,S,A,f,m,L,a,t,T,U,q,j,k,r,h,y,v,b,w,g,e,l,z,i⟩ := real
  refine ⟨s,S,A,f,m,L,a,t,T,U,q,j,k,r,h,y,v,b,w,g,e,l,z,?_⟩
  intro p hp u n
  obtain ⟨P,d,exp,upper,red⟩ := i p hp u n
  let c : AxisField s := ⟨S,A,f,m,L,r,b.1⟩
  let o : Curve s := ⟨T,U,M.app A p,P,exp⟩
  have e' : joinVal M f a a = positiveCode (1 : MagnitudeCut s) := by
    unfold positiveCode
    rw [MagnitudeCut.one_obj,e]
  have exact' := linear_exact upper (fun _ x => lower_linear (c := c) cp k w e' o neg red x)
  exact ⟨P,d,exp,⟨fun h' => (exact'.2.2 h').elim,by intro h'; cases h'⟩,exact'⟩

theorem ground_banach (real : PositiveBanach M) : RealDecision M true := by
  obtain ⟨s,S,A,f,m,L,a,t,T,U,q,j,k,r,h,y,v,b,w,g,e,l,z,i⟩ := real
  refine ⟨s,S,A,f,m,L,a,t,T,U,q,j.le,k.le,r,h,y,v,b,w,g,e,l,z,?_⟩
  intro p hp u n
  obtain ⟨P,d,exp,host⟩ := i p hp u n
  exact ⟨P,d,exp,⟨fun _ => rfl,fun _ => real_single_host host⟩,host⟩

def Independence (E : CohenExtension.{0}) :=
  GroundAndUpper E ∧ RealBounds E.extension ∧ PositiveGroups E.ground ∧
  ExactGroups E.extension ∧ RealDecision E.ground true ∧ RealDecision E.extension false ∧
  ∃ b, E.ground.Next E.ground.K b ∧
    E.extension.Equinum (E.extension.power E.extension.K) (E.includeGround b)

theorem internal_decisions (h : IU16410.ConZFC) : ∃ E : CohenExtension.{0}, Independence E := by
  obtain ⟨E,g,r,p,j,o,a⟩ := group_independence_17_9_6 h
  have raw := g
  obtain ⟨_,_,_,_,_,_,_,_,_,b,_,_,_,c,_⟩ := raw
  exact ⟨E,g,r,p,j,ground_banach b,extension_banach (continuum_power E.extension c) r o,a⟩

end IU1796.Lower
