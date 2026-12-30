import B2RefusedTrials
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

variable {V₀ E₁ E₂ o c' : V.obj}

variable {a' : actualAlphabet V δ} {G' D' T' U' γ' : N₀.obj}

def trackedFailure (M : Presentation O) (R : V.obj) :=
  ∃ γ T U d e K L B β X Z 𝒥 π κ ξ P Q,
    comparisonPacket M R γ T U d e K L B β X Z 𝒥 ∧
    axisPacket M R π κ γ ξ T U P Q ∧
    ∃ S, ∃ g : Generic O S, ∃ p ∈ S, ∃ b F J H I Z₀ W,
      V.mem b X ∧ forcesGap M γ T U (oldLabel M V.empty) b p ∧
      freshGap (checkInclusion M g) γ T U (extension M g).empty (g.name b) ∧
      (∀ {S' : Set V.obj} (g' : Generic O S'), p ∈ S' →
        sameChallenge M γ T U d e K L B X (oldLabel M V.empty) b 𝒥 g') ∧
      fullSystem V d F e J K ∧ fullSystem V d H e I L ∧
      V.Product V.omega V.omega Z₀ ∧ V.Product V.omega Z₀ W ∧
      let x := decisionRoot M d J I K L b W
      rejectedRoot V x ∧ ∃ α Y R₀ β' f A T₀ u 𝒥₀, Marked V α Y R₀ β' f A T₀ u x ∧
        sharpLiteralConstructible V A x ∧
        forcingTail V (sharpLiteralConstructible V A) 𝒥₀ (fun y => y = A) β' ∧
        badWitness V sharpEMTheta A ∧ failedTrials V A β' 𝒥₀

theorem originalSign.tracked [Countable V.obj]
    (u : originalSign V R) (h : allLiteralTails V) (M : Presentation O) :
    (∃ ξ P Q, projectionWitness M R ξ P Q) ∨ trackedFailure M R := by
  obtain ⟨γ,T,U,d,e,K,L,B,β,X,Z,𝒥,π,κ,ξ,P,Q,c,x,w⟩ := u.actual_axes h M
  by_cases a : ∃ S, ∃ _ : Generic O S, secondChallenge M γ T U d e K L B X 𝒥 S
  · obtain ⟨S,g,y⟩ := a
    obtain ⟨p,v,b,F,J,H,I,t,l,r,s,z⟩ := c.refuses_root y
    obtain ⟨Z₀,o⟩ := V.cartesian V.omega V.omega
    obtain ⟨W,m⟩ := V.cartesian V.omega Z₀
    have f := z Z₀ W o m
    refine .inr ⟨γ,T,U,d,e,K,L,B,β,X,Z,𝒥,π,κ,ξ,P,Q,c,x,S,g,p,v,b,F,J,H,I,Z₀,W,t,l,
      ?_,fun {_} g' j => c.challenge l g' j,r,s,o,m,f,f.witness h⟩
    rw [←forcedEmpty M g]
    exact (forcesGap.truth c.trees.1 M g).mpr ⟨p,v,l⟩
  refine .inl ⟨ξ,P,Q,⟨π,κ,γ,T,U,x⟩,?_⟩
  intro S g
  exact ⟨(w g).2.1.mpr (fun u' => a ⟨S,g,u'⟩),(w g).2.2⟩

theorem trackedFailure.missing (r : trackedFailure M R) :
    ¬silverHolds V (silverEvery sharpEMTheta) := by
  rintro v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,A,_,_,_,_,_,_,b,_⟩ := r
  obtain ⟨y,t⟩ := (silver_every _ _).mp v A
  exact b.2 y t

end IU13B2.Dyadic.InternalTree.Loom
