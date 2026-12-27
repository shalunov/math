import PrimeCoefficient1796
import SamePairBanach1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- A single prime works against all short lists for this variety. -/
def VarietyWitnesses (M : ZFCModel.{0}) :=
  ∀ L, NontrivialSystem M L → ∃ p, NatPrime M p ∧ ExponentVariety M L p ∧
    ∃ C : GroupCode M, Satisfies C L ∧ Abelian C ∧ Killed C p ∧ GeneratedCycle C p ∧
      M.Equinum p C.carrier ∧
      ∀ Z, HostFamily M Z → ¬ M.AtMost (M.power M.K) Z →
        ∃ H : GroupCode M, ∃ t, Metrizable H t ∧ WeightLE H t M.K ∧
          Abelian H ∧ Satisfies H L ∧ ¬ ReceivesOne Z H t

theorem variety_witnesses (h : Omits M) : VarietyWitnesses M := by
  intro L g
  obtain ⟨p,q,law,C,s,a,k,c,f⟩ := prime_coefficient M L g
  refine ⟨p,q,law,C,s,a,k,c,f,?_⟩
  intro Z hz b
  obtain ⟨x,_,ne,u,_⟩ := c
  obtain ⟨H,t,m,d,j,w,r⟩ := group_omitted ((h _ hz).resolve_left b) C u.base ne
  exact ⟨H,t,m,d,j a,w _ s,r⟩

def ModelSide (positive : Bool) (M : ZFCModel.{0}) :=
  M.Next M.omega M.omegaOne ∧ M.IsAleph M.omegaOne M.K ∧
  VarietyReduction M ∧ RealDecision M positive ∧
  (if positive then M.GCH ∧ PositiveGroups M else ExactGroups M ∧ VarietyWitnesses M)

def DecisionPair (E : CohenExtension.{0}) :=
  Independence E ∧ ModelSide true E.ground ∧ ModelSide false E.extension

theorem consistency_pair (h : IU16410.ConZFC) : ∃ E : CohenExtension.{0}, DecisionPair E := by
  obtain ⟨E,b⟩ := internal_decisions h
  have d := b
  obtain ⟨g,_,pos,neg,r,t,_⟩ := d
  have u := g
  obtain ⟨gch,raw,pr,i,j,_,_,_,_,_,a,k,_⟩ := u
  exact ⟨E,b,⟨i,j,prime_coefficient _,r,gch,pos⟩,
    ⟨a,k,prime_coefficient _,t,neg,variety_witnesses (cohen_omission E raw pr)⟩⟩

theorem relative_zfc_17_9_6 :
    (IU16410.ConZFC ↔ ∃ E : CohenExtension.{0}, DecisionPair E) ∧
    (IU16410.ConZFC ↔ IU16410.Consistent (ModelSide true)) ∧
    (IU16410.ConZFC ↔ IU16410.Consistent (ModelSide false)) := by
  refine ⟨⟨consistency_pair,fun ⟨E,_⟩ => ⟨E.ground⟩⟩,
    ⟨?_,fun ⟨M,_⟩ => ⟨M⟩⟩,⟨?_,fun ⟨M,_⟩ => ⟨M⟩⟩⟩
  · intro h
    obtain ⟨E,_,a,_⟩ := consistency_pair h
    exact ⟨E.ground,a⟩
  intro h
  obtain ⟨E,_,_,b⟩ := consistency_pair h
  exact ⟨E.extension,b⟩

end IU1796.Lower
