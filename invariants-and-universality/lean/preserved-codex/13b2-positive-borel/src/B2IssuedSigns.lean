import B2BranchOffers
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

def issuedSigns (V : ZFCModel.{0}) (δ : V.obj) :=
  ∃ G : SharpEMDecoder V, ∃ c, entrySymbol G c ∧
    ∀ a : actualAlphabet V δ, ∃ d, lengthRead V δ (V.app a.H δ) d ∧
      ∀ R ξ P Q, projectionWitness (levyPresentation V δ) R ξ P Q →
        exactProjections V a.ext R ξ P Q (a.emb.j ξ) (a.emb.j P) (a.emb.j Q) ∧
          issuedTree G a d c P ξ ∧ issuedTree G a d c Q ξ

theorem issuedSigns.make (t : allLiteralTails V) (l : Woodin V δ) :
    issuedSigns V δ := by
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨c,s⟩ := entrySymbol.make G
  refine ⟨G,c,s,?_⟩
  intro a
  obtain ⟨d,r,q⟩ := a.fresh_systems l
  exact ⟨d,r,fun _ ξ P Q h => ⟨(h.2 a.gen).1,issuedTree.make t l s q r P ξ,
    issuedTree.make t l s q r Q ξ⟩⟩

def actualSignedOffers (V : ZFCModel.{0}) :=
  AssertionI V ∧ DyadicAgreement V ∧ allLiteralTails V ∧ graphSpans V ∧
    allSignedProjections V ∧ ∃ δ, Woodin V δ ∧ V.mem V.omegaTwo δ ∧
      Nonempty (actualAlphabet V δ) ∧ issuedSigns V δ

theorem originalGameInputs.issued (q : originalGameInputs V) : actualSignedOffers V := by
  obtain ⟨a,b,t,h,f,δ,l,y,z,_⟩ := q
  exact ⟨a,b,t,h,f,δ,l,y,z,issuedSigns.make t l⟩

theorem sharp_signed_offers (s : IU16410.Consistent (fun V =>
    (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery sharpEMTheta))) :
    IU16410.Consistent actualSignedOffers := by
  obtain ⟨V,h⟩ := sharp_forced_game_inputs s
  exact ⟨V,h.issued⟩


end IU13B2.Dyadic.InternalTree.Loom
