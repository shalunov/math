import B2ReachedSide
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
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

def signedOpenings (V : ZFCModel.{0}) (δ : V.obj) :=
  ∃ G : SharpEMDecoder V, ∃ c, entrySymbol G c ∧
    ∀ R, originalSign V R → ∃ ξ P Q, projectionWitness (levyPresentation V δ) R ξ P Q ∧
      ∀ a : actualAlphabet V δ, ∃ d, lengthRead V δ (V.app a.H δ) d ∧
        issuedTree G a d c P ξ ∧ issuedTree G a d c Q ξ ∧
        signedPlayCoverage G a d c R ξ P Q

theorem issuedSigns.openings (w : issuedSigns V δ) (s : allSignedProjections V) :
    signedOpenings V δ := by
  obtain ⟨G,c,k,t⟩ := w
  refine ⟨G,c,k,?_⟩
  intro R r
  obtain ⟨ξ,P,Q,u⟩ := s _ r _ (levyPresentation V δ)
  refine ⟨ξ,P,Q,u,?_⟩
  intro a
  obtain ⟨d,h,l⟩ := t a
  obtain ⟨e,p,q⟩ := l R ξ P Q u
  exact ⟨d,h,p,q,reachedSide.coverage p q e⟩

def openedOutcome (V : ZFCModel.{0}) :=
  ∃ δ, Woodin V δ ∧ V.mem V.omegaTwo δ ∧ Countable V.obj ∧
    AssertionI V ∧ DyadicAgreement V ∧ allLiteralTails V ∧ graphSpans V ∧
    allSignedProjections V ∧ Nonempty (actualAlphabet V δ) ∧ signedOpenings V δ ∧
      (pairedResult V ∨ ∃ R, originalSign V R ∧ noTable V R)

theorem spanRun.openings (r : spanRun V δ) :
    IU16410.Consistent openedOutcome := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,k,_,ct,res,t,s,p,a,y⟩ := r
  refine ⟨_,_,w,k,ct,res.2.2.2.1,res.2.2.2.2.1,t,s,p,a,(issuedSigns.make t w).openings p,?_⟩
  rcases y with z|⟨_,_,_,_,_,R,N,_,_,_,_,_,_,_,u,v,_,_,_,_,_,_,_,_,e,_⟩
  · exact .inl z
  exact .inr (e.elim (fun h => ⟨R,u,h.1⟩) (fun h => ⟨N,v,h.1⟩))

theorem sharp_openings (s : IU16410.Consistent (fun V =>
    (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery sharpEMTheta))) :
    IU16410.Consistent openedOutcome := by
  obtain ⟨_,_,_,_,_,r⟩ := sharp_span_run s
  exact r.openings

theorem sizeKappaGood.openings (u : sizeKappaGood V κ) (w : Woodin V δ)
    (d : V.mem δ κ) (a : Inaccessible V κ) : IU16410.Consistent openedOutcome := by
  obtain ⟨_,_,_,_,_,r⟩ := u.span_run w d a
  exact r.openings


end IU13B2.Dyadic.InternalTree.Loom
