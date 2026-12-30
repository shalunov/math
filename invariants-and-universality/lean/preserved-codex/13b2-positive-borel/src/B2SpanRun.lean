import B2SpanFailure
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
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}

def spanRun (V : ZFCModel.{0}) (δ : V.obj) :=
  ∃ G, ∃ z : Generic (first V) G,
    let W := Ext z
    CH W ∧ allLiteralTails W ∧ graphSpans W ∧
    ∃ P L T D φ ψ, ∃ sys : Construction.System W P L T D φ ψ,
      GroundResults sys ∧ ∃ G', ∃ g : Generic (internalOrder sys.iter.orderOn) G',
        let M := Cross.graph sys.iter.orderOn
        let E := extension M g
        let δ' := (checkInclusion M g).j (ck z δ)
        Woodin E δ' ∧ E.mem E.omegaTwo δ' ∧ E.sub E.omegaOne δ' ∧ Countable E.obj ∧
        FinalResults sys M g ∧ allLiteralTails E ∧ graphSpans E ∧ allSignedProjections E ∧
        Nonempty (actualAlphabet E δ') ∧ (pairedResult E ∨ (¬pairedResult E ∧ spanLoss M g δ'))

theorem actualRun.spans (r : actualRun V δ) (s : graphSpans V) : spanRun V δ := by
  obtain ⟨G,z,h,k,P,L,T,D,φ,ψ,sys,u,G',g,p,j,a,m,t,b,v,c⟩ := r
  have h₁ := s.preserve (pres V) z
  have h₂ := h₁.preserve (Cross.graph sys.iter.orderOn) g
  have q := h₂.projections b
  refine ⟨G,z,h,k,h₁,P,L,T,D,φ,ψ,sys,u,G',g,p,j,a,m,t,b,h₂,q,v,?_⟩
  exact c.imp id (fun n => ⟨n.1,n.2.1.span p q⟩)

theorem sharp_span_run (s : IU16410.Consistent (fun V =>
    (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery sharpEMTheta))) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧ silverHolds V (silverEvery sharpEMTheta) ∧
      ∃ δ, Woodin V δ ∧ spanRun V δ := by
  obtain ⟨M,c,y,δ,w,r⟩ := actual_sharp_reduction s
  exact ⟨M,c,y,δ,w,r.spans (silver_spans y)⟩

end IU13B2.Dyadic.InternalTree.Loom
