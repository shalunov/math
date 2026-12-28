import FourModels1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

/-- The forcing assertion with an arbitrary transitive ground as in the statement.
    No external countability is used here. Both graph endings have the very same
    intermediate name, the plain order retains the same two ground factors. -/
theorem lmsw56_forcing (B : Ground M l) :
    ∃ a b c t, Levels M l a b c t ∧
      (∃ D : FirstStages M a c t, ∀ G, Generic D.full G → FirstOutcome D b G) ∧
      ∃ P : Plain M a b c, ∃ O H X F J, ∃ C : Comparison P O H, SignedStage C X F J ∧
        ∃ τ r, ∃ A : Continuation C τ r, ThreeEndings A := by
  obtain ⟨a,b,c,t,v⟩ := B.levels
  obtain ⟨D⟩ := m3_exists B v
  obtain ⟨P⟩ := plain_exists B v
  obtain ⟨_,_,_,_,_,C,s⟩ := signed_stage B v P
  exact ⟨_,_,_,_,v,⟨D,fun _ g => first_outcome B v D g⟩,P,_,_,_,_,_,C,s,three_endings B v s⟩

/-- Ordinary realizations of both clauses. Countability of the ground is
    used only to choose the two starting filters. The other filters are
    genuine projections. All three alternatives keep the same ordinals. -/
theorem lmsw56 [Countable ↥M] (B : Ground M l) :
    ∃ a b c t, Levels M l a b c t ∧
      (∃ D : FirstStages M a c t, ∃ G, Generic D.full G ∧ FirstOutcome D b G ∧
        UniversalFour (extension D.full G) c) ∧
      ∃ P : Plain M a b c, ∃ O H X F J, ∃ C : Comparison P O H, SignedStage C X F J ∧
        ∃ τ r, ∃ A : Continuation C τ r, ThreeEndings A ∧
          ∃ G I K, Synchronized A G I K ∧
            GraphUniversal (extension C.graph (restrictFilter C.graph G)) b
              (val C.graph (restrictFilter C.graph G) C.host) ∧
            UniversalSquare (extension C.graph (restrictFilter C.graph G)) b
              (val C.graph (restrictFilter C.graph G) τ) ∧
            CodedSigmaOutcome (extension A.full G) a b c ∧
            AbstractOutcome (extension C.full I) a b c ∧
            PlainOutcome (extension P.full K) a b c := by
  obtain ⟨_,_,_,_,v,⟨D,d⟩,_,_,_,_,_,_,C,s,_,_,A,h⟩ := lmsw56_forcing B
  obtain ⟨Z,z⟩ := m3_sample B v D
  obtain ⟨G,I,K,j⟩ := simultaneous B v s A
  have k := (h.intermediate _ (A.above.generic B.space j.positive)).2
  exact ⟨_,_,_,_,v,⟨D,Z,z,d Z z,(d Z z).universal⟩,_,_,_,_,_,_,C,s,_,_,A,h,
    G,I,K,j,k.1,k.2,h.positive G j.positive,h.cohen I j.cohen,h.plain K j.plain⟩

end IU1634.Internal
