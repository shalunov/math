import B2SilverMismatch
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

def silverMismatch (M : Presentation O) (π J I K L b : V.obj) :=
  ∃ W B i κ χ j U O₀ C₀ E₀ S₀ w γ A D P Q ξ,
    silverAt V sharpEMTheta B w ∧
    silverContext M π J I K L b W B i κ χ j U O₀ C₀ E₀ S₀ (sharpEMWordPoint V B w) ∧
    stripLetters V κ γ A D ∧ rankTree V π γ κ K J A D P ∧ rankTree V π γ κ L I A D Q ∧
    V.Product V.omega χ ξ ∧
    (typedMismatch M π J I K L b W B i κ χ j U O₀ C₀ E₀ S₀ γ P ξ ∨
      typedMismatch M π J I K L b W B i κ χ j U O₀ C₀ E₀ S₀ γ Q ξ)

theorem breaksTuples.actual (h : breaksTuples M π J I K L b)
    (s₁ : silverHolds V (silverEvery sharpEMTheta)) :
    silverMismatch M π J I K L b := by
  obtain ⟨W,B,i,κ,χ,j,U,O₀,C₀,E₀,S₀,w,a,v⟩ := silverContext.make s₁ M π J I K L b
  obtain ⟨γ,A,D,l⟩ := stripLetters.make V κ
  obtain ⟨P,p⟩ := rankTree.make V π γ κ K J A D
  obtain ⟨Q,q⟩ := rankTree.make V π γ κ L I A D
  obtain ⟨ξ,z⟩ := V.cartesian V.omega χ
  have o := (sharp_actual_em_tail_sound v.frame.tail).ord _ v.frame.strip.cap
  have r := h κ γ A D P Q o l p q χ ξ v.frame.strip.strip z
  exact ⟨W,B,i,κ,χ,j,U,O₀,C₀,E₀,S₀,w,γ,A,D,P,Q,ξ,a,v,l,p,q,z,r.imp v.mismatch v.mismatch⟩

def markedException (M : Presentation O) (γ T U d e K L X : V.obj) (S : Set V.obj) :=
  ∃ p ∈ S, ∃ b F J H I, V.mem b X ∧ forcesGap M γ T U (oldLabel M V.empty) b p ∧
    fullSystem V d F e J K ∧ fullSystem V d H e I L ∧
    silverMismatch M d J I K L b ∧
    ∀ q, IU11121.Forcing.Refines O q p → ∃ r s, bitFork M q b r s ∧
      ¬∃ t, IU11121.Forcing.Refines O t r ∧ IU11121.Forcing.Refines O t s

theorem comparisonPacket.marked_iff [Countable V.obj]
    (c : comparisonPacket M R γ T U d e K L B β X Z 𝒥)
    (h : silverHolds V (silverEvery sharpEMTheta)) :
    secondChallenge M γ T U d e K L B X 𝒥 S ↔ markedException M γ T U d e K L X S := by
  constructor
  · intro u
    obtain ⟨p,y,b,F,J,H,I,k,z,v,w,r,l⟩ := c.tuple_gate u
    exact ⟨p,y,b,F,J,H,I,k,z,v,w,r.actual h,l⟩
  rintro ⟨p,y,b,_,_,_,_,k,z,_,_,_,l⟩
  refine ⟨p,y,b,k,z,fun {_} g' v => c.challenge z g' v,?_⟩
  intro q x
  obtain ⟨s₁,s₂,d₀,u⟩ := l _ x
  exact ⟨s₁,s₂,d₀,(z.down x).down d₀.1,(z.down x).down d₀.2.1,u⟩

end IU13B2.Dyadic.InternalTree.Loom
