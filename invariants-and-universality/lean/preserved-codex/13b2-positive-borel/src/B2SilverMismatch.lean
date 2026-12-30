import B2SilverPacket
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

def typedMismatch (M : Presentation O) (π J I K L b W B i κ χ _j U _O₀ C₀ E₀ S₀ γ T ξ : V.obj) :=
  ∃ q n m F f z t w v α β u r a a', O.valid q ∧ V.mem n V.omega ∧ V.mem m V.omega ∧
    V.Product V.omega m F ∧ V.Map f n F ∧ risingTuple V m χ z ∧ risingTuple V m χ t ∧
    V.Map w n ξ ∧ V.Map v n ξ ∧ spelled V f z w ∧ spelled V f t v ∧
    V.mem q U ∧ V.mem f U ∧ decisionCodes M π J I K L b W B i q f α β u r ∧
    sameType V U C₀ S₀ B i m κ z t ∧ V.mem a E₀ ∧ V.mem a' E₀ ∧
    tupleRow V B m κ z a ∧ tupleRow V B m κ t a' ∧
    (∀ c, V.mem c C₀ → (V.atPair S₀ c a ↔ V.atPair S₀ c a')) ∧
    variesDecision M γ T (oldLabel M V.empty) b w v q

theorem silverContext.mismatch (h : silverContext M π J I K L b W B i κ χ j U O₀ C₀ E₀ S₀ 𝒥₀)
    (t : tupleDisagreement M γ T (oldLabel M V.empty) b χ ξ) :
    typedMismatch M π J I K L b W B i κ χ j U O₀ C₀ E₀ S₀ γ T ξ := by
  obtain ⟨q,n,m,F,f,z,y,w,v,d,h₁,h₂,x,k,l,r,h₃,h₄,s₁,s₂,g⟩ := t
  obtain ⟨α,β,u,r',p⟩ := h.codes d h₁ h₂ x k
  obtain ⟨q₀,f₀⟩ := h.inputs d h₁ h₂ x k
  obtain ⟨a,a',m₁,m₂,t₁,t₂,t₃⟩ := h.frame.rows h₂ l r
  have o := sharp_actual_em_cut_stock h.frame.cut
  exact ⟨q,n,m,F,f,z,y,w,v,α,β,u,r',a,a',d,h₁,h₂,x,k,l,r,h₃,h₄,s₁,s₂,q₀,f₀,p,
    h.frame.fullType h₂ l r,(o _).mpr m₁,(o _).mpr m₂,t₁,t₂,t₃,g⟩

end IU13B2.Dyadic.InternalTree.Loom
