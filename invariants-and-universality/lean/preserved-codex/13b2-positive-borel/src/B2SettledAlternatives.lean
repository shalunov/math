import B2ExactPolicies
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

variable {P' I' : a'.ext.obj}

def commonIssuer (a : actualAlphabet V δ) :=
  ∃ d, ∀ H, V.sub H (V.app a.H δ) → ∃ κ, V.Card κ ∧
    ∀ θ, V.Ordinal θ → V.mem δ θ → ∃ R P I, moveSystem a H κ θ d R ∧
      issuerRun a d R P I ∧ a.ext.app P a.ext.empty = a.emb.j κ ∧
      stableOffers a.ext (a.emb.j R) a.F P I (a.emb.j d) ∧
      ∀ N γ T U, projectionWitness (levyPresentation V δ) N γ T U →
        localSigns a d R P I N γ T U ∧ (¬won V N → policySplit a d R P I γ T U)

theorem actualAlphabet.common (a : actualAlphabet V δ) (w : Woodin V δ) :
    commonIssuer a := by
  obtain ⟨d,v⟩ := a.bank w
  refine ⟨d,?_⟩
  intro H l
  obtain ⟨κ,k,q⟩ := v _ l
  refine ⟨κ,k,?_⟩
  intro θ o b
  obtain ⟨R,P,I,s,r,z⟩ := q _ o b
  exact ⟨R,P,I,s,r,z,r.stable_all s,fun _ _ _ _ p => ⟨r.local_signs s p,r.policy_split s p⟩⟩

def namedBarrier (M : Presentation O) (R : V.obj) :=
  ∃ γ T U d e K L B β X Z 𝒥, comparisonPacket M R γ T U d e K L B β X Z 𝒥 ∧
    ∃ S, ∃ g : Generic O S, ∃ p ∈ S, ∃ b F J H I Z₀ W,
      V.mem b X ∧ forcesGap M γ T U (oldLabel M V.empty) b p ∧
      freshGap (checkInclusion M g) γ T U (extension M g).empty (g.name b) ∧
      fullSystem V d F e J K ∧ fullSystem V d H e I L ∧
      V.Product V.omega V.omega Z₀ ∧ V.Product V.omega Z₀ W ∧
      let x := decisionRoot M d J I K L b W
      (∃ A γ J, sharpEMCodes V A x ∧ V.Ordinal γ ∧ V.sub A γ ∧
        forcingTail V (sharpLiteralConstructible V A) J (fun y => y = A) γ ∧
        badWitness V sharpEMTheta A ∧ packetBarrier V A γ J) ∧
      ∀ A γ J, sharpEMCodes V A x → V.Ordinal γ → V.sub A γ →
        forcingTail V (sharpLiteralConstructible V A) J (fun y => y = A) γ →
        packetBarrier V A γ J

theorem trackedFailure.named (l : trackedFailure M R) : namedBarrier M R := by
  obtain ⟨γ,T,U,d,e,K,L,B,β,X,Z,𝒥,_,_,_,_,_,c,_,S,g,p,y,b,F,J,H,I,Z₀,W,
    w,z,u,_,h,i,o,m,r,α,Y,R₀,β',f,A,T₀,v,𝒥₀,t,_,a,k,q⟩ := l
  exact ⟨γ,T,U,d,e,K,L,B,β,X,Z,𝒥,c,S,g,p,y,b,F,J,H,I,Z₀,W,w,z,u,h,i,o,m,
    ⟨A,β',𝒥₀,⟨α,Y,R₀,β',f,T₀,v,t⟩,t.addresses.ord,t.bounded,a,k,q.barrier⟩,
    fun _ _ _ n l' a' => r.barrier n l' a'⟩

end IU13B2.Dyadic.InternalTree.Loom
