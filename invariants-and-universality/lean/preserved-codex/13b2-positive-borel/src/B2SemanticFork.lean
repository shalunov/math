import B2TrueDecisions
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

def testSeparation (M : Presentation O) (π J I K L b p W B i κ χ U C₀ S₀ γ T ξ : V.obj) :=
  ∃ q r s n m F f z t w v k, IU11121.Forcing.Refines O q p ∧ bitFork M q b r s ∧
    V.mem n V.omega ∧ V.mem m V.omega ∧ V.Product V.omega m F ∧ V.Map f n F ∧
    risingTuple V m χ z ∧ risingTuple V m χ t ∧ V.Map w n ξ ∧ V.Map v n ξ ∧
    spelled V f z w ∧ spelled V f t v ∧ sameType V U C₀ S₀ B i m κ z t ∧
    V.mem r U ∧ V.mem s U ∧ V.mem f U ∧
    (∃ α β u v, decisionCodes M π J I K L b W B i r f α β u v) ∧
    (∃ α β u v, decisionCodes M π J I K L b W B i s f α β u v) ∧
    V.mem k V.omega ∧
    (∀ {G : Set V.obj} (g : Generic O G), r ∈ G → g.mem (check M g k) (g.name b)) ∧
    (∀ {G : Set V.obj} (g : Generic O G), s ∈ G → ¬g.mem (check M g k) (g.name b)) ∧
    separatesRanks M γ T (oldLabel M V.empty) b r s w ∧
    ¬separatesRanks M γ T (oldLabel M V.empty) b r s v ∧
    ∃ ρ, trueHeight M γ T (oldLabel M V.empty) b q v ρ

theorem markedFork.separates [Countable V.obj]
    (h : markedFork M π J I K L b p W B i κ χ U C₀ S₀ γ T ξ) :
    testSeparation M π J I K L b p W B i κ χ U C₀ S₀ γ T ξ := by
  obtain ⟨q,r,s,n,m,F,f,z,t,w,v,d,l,y₀,y₁,p',g₀,u,u',w₀,v₀,t₀,t₁,z₀,
    _,j₁,j₂,j₃,k₁,k₂,⟨α,β,ne,x₁,x₂⟩,_,ρ,b₀⟩ := h
  obtain ⟨k,h₁,h₂,h₃⟩ := l.fixed
  have a₁ : settles M γ T (oldLabel M V.empty) b r w α := x₁
  have a₂ : settles M γ T (oldLabel M V.empty) b s w β := x₂
  exact ⟨q,r,s,n,m,F,f,z,t,w,v,k,d,l,y₀,y₁,p',g₀,u,u',w₀,v₀,t₀,t₁,z₀,j₁,j₂,j₃,k₁,k₂,h₁,h₂,h₃,
    ⟨α,β,ne,a₁.true_height,a₂.true_height⟩,
    fun a => a.conflict l.1 l.2.1 b₀.true_height,ρ,b₀.true_height⟩


end IU13B2.Dyadic.InternalTree.Loom
