import B2SignedViolation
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

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

/-- No change of universe when passing from the original obstruction
    to an internal first failure in one of the two actual games. -/
def descentOutcome (V : ZFCModel.{0}) :=
  ∃ δ, Woodin V δ ∧ V.mem V.omegaTwo δ ∧ Countable V.obj ∧
    AssertionI V ∧ DyadicAgreement V ∧ allLiteralTails V ∧ graphSpans V ∧
    allSignedProjections V ∧ Nonempty (actualAlphabet V δ) ∧ signedOpenings V δ ∧
      (pairedResult V ∨ ∃ R ξ P Q, originalSign V R ∧ noTable V R ∧
        projectionWitness (levyPresentation V δ) R ξ P Q ∧
        ∃ G : SharpEMDecoder V, ∃ c, entrySymbol G c ∧
          ∀ a : actualAlphabet V δ, ∃ d, lengthRead V δ (V.app a.H δ) d ∧
            cofinalSystems a d ∧ issuedTree G a d c P ξ ∧ issuedTree G a d c Q ξ ∧
            signedPlayCoverage G a d c R ξ P Q ∧ signedViolation G a d c ξ P Q)

theorem openedOutcome.descent (u : openedOutcome V) : descentOutcome V := by
  obtain ⟨δ,l,b',m,s,r,t,y,h,v,g,z⟩ := u
  refine ⟨δ,l,b',m,s,r,t,y,h,v,g,?_⟩
  rcases z with e|⟨R,p,n⟩
  · exact .inl e
  obtain ⟨ξ,P,Q,w⟩ := h R p _ (levyPresentation V δ)
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨c,e⟩ := entrySymbol.make G
  refine .inr ⟨R,ξ,P,Q,p,n,w,G,c,e,?_⟩
  intro a
  obtain ⟨d,d₀,q⟩ := a.fresh_systems l
  have t₁ := issuedTree.make t l e q d₀ P ξ
  have t₂ := issuedTree.make t l e q d₀ Q ξ
  exact ⟨d,d₀,q,t₁,t₂,reachedSide.coverage t₁ t₂ (w.2 a.gen).1,
    w.violations n l e q d₀ t₁ t₂⟩

theorem sharp_descent (s : IU16410.Consistent (fun V =>
    (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery sharpEMTheta))) :
    IU16410.Consistent descentOutcome := by
  obtain ⟨V,u⟩ := sharp_openings s
  exact ⟨V,u.descent⟩

theorem sizeKappaGood.descent (u : sizeKappaGood V κ) (w : Woodin V δ)
    (d : V.mem δ κ) (a : Inaccessible V κ) : IU16410.Consistent descentOutcome := by
  obtain ⟨_,e⟩ := u.openings w d a
  exact ⟨_,e.descent⟩


end IU13B2.Dyadic.InternalTree.Loom
