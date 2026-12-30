import B2TupleDisagreement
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

def breaksTuples (M : Presentation O) (π J I K L b : V.obj) :=
  ∀ κ γ A D P Q, V.Ordinal κ → stripLetters V κ γ A D →
    rankTree V π γ κ K J A D P → rankTree V π γ κ L I A D Q →
    ∀ χ ξ, longStrip V χ κ → V.Product V.omega χ ξ →
      tupleDisagreement M γ P (oldLabel M V.empty) b χ ξ ∨
      tupleDisagreement M γ Q (oldLabel M V.empty) b χ ξ

theorem spread.tuples (h : spread M π J I K L b) :
    breaksTuples M π J I K L b := by
  intro κ γ A D P Q o l r₁ r₂ χ ξ w c
  obtain ⟨X,u,t,a₀⟩ := w.firstBlock
  obtain ⟨Z,d⟩ := V.cartesian V.omega X
  have z := StemCode.count_product d (sub_bound (fun _ v => v)) t
  obtain ⟨Y,y,k⟩ := pairColors M γ P Q (oldLabel M V.empty) b z
  rcases h _ _ _ _ _ _ l r₁ r₂ _ _ w c Y y with q|q
  · exact .inl (q.disagree o w.1 c d u a₀ (fun _ _ _ i m v => k _ _ _ i m (.inl v)))
  exact .inr (q.disagree o w.1 c d u a₀ (fun _ _ _ i m v => k _ _ _ i m (.inr v)))

theorem comparisonPacket.tuple_gate [Countable V.obj]
    (c : comparisonPacket M R γ T U d e K L B β X Z 𝒥)
    (h : secondChallenge M γ T U d e K L B X 𝒥 S) :
    ∃ p ∈ S, ∃ b F J H I, V.mem b X ∧ forcesGap M γ T U (oldLabel M V.empty) b p ∧
      fullSystem V d F e J K ∧ fullSystem V d H e I L ∧ breaksTuples M d J I K L b ∧
      ∀ q, IU11121.Forcing.Refines O q p → ∃ r s, bitFork M q b r s ∧
        ¬∃ t, IU11121.Forcing.Refines O t r ∧ IU11121.Forcing.Refines O t s := by
  obtain ⟨p,y,b,F,J,H,I,k,z,v,w,r,l⟩ := c.spread_gate h
  exact ⟨p,y,b,F,J,H,I,k,z,v,w,r.tuples,l⟩

end IU13B2.Dyadic.InternalTree.Loom
