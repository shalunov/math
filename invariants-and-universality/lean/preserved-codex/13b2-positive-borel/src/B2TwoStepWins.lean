import B2WinConclusion
import B2PreparedWins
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

theorem finalDecisions.conclusion [Countable V.obj] {P L U D₀ : V.obj} {φ ψ : Formula}
    (h : allLiteralTails V) (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    (w : finalDecisions M g) :
    sameWorldBT (extension M g) ∧ IU13B.ModelBT.Conclusion (extension M g) := by
  have b := w.tests h sys hc M g
  exact ⟨b.in_one_model,b.printedTests⟩

/-- Choose both generics before requiring the two decisions. -/
theorem prepared_run [Countable V.obj] {δ : V.obj} (w : Woodin V δ)
    (h : hasMarkedTails V) :
    ∃ G, ∃ z : Generic (first V) G,
      let W := Ext z
      CH W ∧ allLiteralTails W ∧ ∃ P L T D φ ψ, ∃ sys : Construction.System W P L T D φ ψ,
        GroundResults sys ∧ ∃ G', ∃ g : Generic (internalOrder sys.iter.orderOn) G',
          let M := Cross.graph sys.iter.orderOn
          let E := extension M g
          let δ' := (checkInclusion M g).j (ck z δ)
          Woodin E δ' ∧ E.mem E.omegaTwo δ' ∧ Countable E.obj ∧ FinalResults sys M g ∧
          allLiteralTails E ∧
          (finalDecisions M g → sameWorldBT E ∧ IU13B.ModelBT.Conclusion E) := by
  obtain ⟨_,_,z,_,_,_,ch,_,P,L,T,D,φ,ψ,sys,a,_,_,_,_,_,_,_,_,g,_,_,_,p,b,c,u⟩ := woodin_run w
  have : Countable (Ext z).obj := extension_countable (pres V) z
  have t := h.firstExtension (pres V) z
  let M := Cross.graph sys.iter.orderOn
  exact ⟨_,z,ch,t,P,L,T,D,φ,ψ,sys,a,_,g,p,b,c,u,t.push M g,
    finalDecisions.conclusion t sys ch M g⟩

end IU13B2.Dyadic.InternalTree.Loom
