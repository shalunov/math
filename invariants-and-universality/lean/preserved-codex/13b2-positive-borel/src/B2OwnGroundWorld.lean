import B2OwnGroundDetermine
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

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


/-- Both original comparisons and the two tests in the very same universe. -/
def signedConclusion (V : ZFCModel.{0}) :=
  (∃ δ, Woodin V δ ∧ V.mem V.omegaTwo δ) ∧ AssertionI V ∧ DyadicAgreement V ∧
    allLiteralTails V ∧ (∀ R, originalSign V R → won V R) ∧ pairedResult V

theorem spanRun.final [Countable V.obj] (r : spanRun V δ) :
    ∃ G, ∃ z : Generic (first V) G, let W := Ext z
      CH W ∧ ∃ P L T D φ ψ, ∃ sys : Construction.System W P L T D φ ψ,
        GroundResults sys ∧ ∃ G', ∃ g : Generic (internalOrder sys.iter.orderOn) G',
          let M := Cross.graph sys.iter.orderOn
          FinalResults sys M g ∧ finalDecisions M g ∧ signedConclusion (extension M g) := by
  obtain ⟨G,z,h,k,_,P,L,T,D,φ,ψ,sys,u,G',g,p,j,_,ct,res,t,_,s,_,_⟩ := r
  let M := Cross.graph sys.iter.orderOn
  have : Countable (Ext z).obj := extension_countable (pres V) z
  have wins := s.wins p j t
  have dec : finalDecisions M g := original_decisions wins
  exact ⟨G,z,h,P,L,T,D,φ,ψ,sys,u,G',g,res,dec,⟨_,p,j⟩,res.2.2.2.1,res.2.2.2.2.1,
    t,wins,finalDecisions.conclusion k sys h M g dec⟩

theorem spanRun.consistent [Countable V.obj] (r : spanRun V δ) :
    IU16410.Consistent signedConclusion := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,c⟩ := r.final
  exact ⟨_,c⟩

theorem signedConclusion.both (h : IU16410.Consistent signedConclusion) :
    IU16410.Consistent pairedResult := by
  obtain ⟨W,_,_,_,_,_,w⟩ := h
  exact ⟨W,w⟩

end IU13B2.Dyadic.InternalTree.Loom
