import B2SpanRun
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

def originalGameInputs (V : ZFCModel.{0}) :=
  AssertionI V ∧ DyadicAgreement V ∧ allLiteralTails V ∧ graphSpans V ∧
    allSignedProjections V ∧ ∃ δ, Woodin V δ ∧ V.mem V.omegaTwo δ ∧
      Nonempty (actualAlphabet V δ) ∧ ∀ a : actualAlphabet V δ, commonIssuer a

theorem spanRun.inputs (h : spanRun V δ) :
    IU16410.Consistent originalGameInputs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,k,_,_,res,t,s,p,a,_⟩ := h
  exact ⟨_,res.2.2.2.1,res.2.2.2.2.1,t,s,p,_,w,k,a,fun m => m.common w⟩

theorem sharp_forced_game_inputs (s : IU16410.Consistent (fun V =>
    (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery sharpEMTheta))) :
    IU16410.Consistent originalGameInputs := by
  obtain ⟨_,_,_,_,_,r⟩ := sharp_span_run s
  exact r.inputs

theorem sizeKappaGood.span_run (u : sizeKappaGood V κ) (w : Woodin V δ)
    (d : V.mem δ κ) (a : Inaccessible V κ) :
    ∃ W : ZFCModel.{0}, Countable W.obj ∧ internalColumns W ∧
      ∃ ε, Woodin W ε ∧ spanRun W ε := by
  obtain ⟨W,c,s,_,ε,z,G,r,l,k,P,L,T,D,φ,ψ,sys,q,G',g,p,j,b,m,t,f,v,out⟩ :=
    u.signed_rank w d a
  let M := Cross.graph sys.iter.orderOn
  have : Countable (Ext r).obj := extension_countable (pres W) r
  have run : actualRun W ε :=
    ⟨G,r,l,k,P,L,T,D,φ,ψ,sys,q,G',g,p,j,b,m,t,f,v,actual_outcome sys l M g k f _⟩
  exact ⟨W,c,s,ε,z,run.spans s.spans⟩

end IU13B2.Dyadic.InternalTree.Loom
