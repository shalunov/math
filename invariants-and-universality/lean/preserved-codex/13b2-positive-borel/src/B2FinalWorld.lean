import B2TwoStepWins
import B2ProjectionPair
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large

theorem woodinCapacity {δ : V.obj} (w : Woodin V δ) (b : V.mem V.omegaTwo δ) :
    V.sub V.omegaOne δ :=
  fun _ i => w.1.1.1.1 _ b _ (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ i)

/-- Every quantifier on the right is evaluated in the actual second
extension. The bound for the ordinal alphabet is the surviving Woodin. -/
def testedExtension (V : ZFCModel.{0}) (δ : V.obj) :=
  ∃ G, ∃ z : Generic (first V) G,
    let W := Ext z
    CH W ∧ allLiteralTails W ∧ ∃ P L T D φ ψ, ∃ sys : Construction.System W P L T D φ ψ,
      GroundResults sys ∧ ∃ G', ∃ g : Generic (internalOrder sys.iter.orderOn) G',
        let M := Cross.graph sys.iter.orderOn
        let E := extension M g
        let δ' := (checkInclusion M g).j (ck z δ)
        Woodin E δ' ∧ E.mem E.omegaTwo δ' ∧ E.sub E.omegaOne δ' ∧
        Countable E.obj ∧ FinalResults sys M g ∧ allLiteralTails E ∧
        ((sameWorldBT E ∧ IU13B.ModelBT.Conclusion E) ∨ undecidedFinal M g)

theorem two_stage_alternative [Countable V.obj] {δ : V.obj} (w : Woodin V δ)
    (h : hasMarkedTails V) : testedExtension V δ := by
  obtain ⟨G,z,ch,u,P,L,T,D,φ,ψ,sys,j,G',g,p,b,c,t,m,v⟩ := prepared_run w h
  refine ⟨G,z,ch,u,P,L,T,D,φ,ψ,sys,j,G',g,p,b,woodinCapacity p b,c,t,m,?_⟩
  exact (Classical.em (finalDecisions (Cross.graph sys.iter.orderOn) g)).imp v
    finalDecisions.otherwise

end IU13B2.Dyadic.InternalTree.Loom
