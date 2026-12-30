import B2ComparisonPacket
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

def sameChallenge (M : Presentation O) (γ T U π d K L B X a b : V.obj)
    (J : V.obj → Prop) (g : Generic O S) :=
  let E := extension M g
  let I := sharpMarkedGenericImage M g B
  let j := check M g
  freshGap (checkInclusion M g) γ T U (g.name a) (g.name b) ∧
    bothRefuted E I (j π) (j d) (j K) (j L) (g.name a) (g.name b) ∧
    (∀ z, E.Ordinal z → ∃ k, V.Ordinal k ∧
      forcingTail E I (checkedTail M g J k) (packetValue M g X) z ∧
      ∀ i, checkedTail M g J k i → ∃ Y, imageCut E I (packetValue M g X) i Y ∧
        (∀ Par, codedCut E I Y Par) ∧
        bothRefuted E (fun u => E.mem u Y) (j π) (j d) (j K) (j L) (g.name a) (g.name b)) ∧
    ∀ {N : ZFCModel.{0}} (η : Inclusion E N), boundsFirst η →
      ¬sectionSearch N (η.j (j π)) (η.j (j K)) (η.j (j d)) (η.j (g.name a)) (η.j (g.name b)) ∧
      ¬sectionSearch N (η.j (j π)) (η.j (j L)) (η.j (j d)) (η.j (g.name a)) (η.j (g.name b))

theorem comparisonPacket.challenge (u : comparisonPacket M R γ T U π d K L B β X Z 𝒥)
    (f : forcesGap M γ T U a b p₀) (g : Generic O S) (p : p₀ ∈ S) :
    sameChallenge M γ T U π d K L B X a b 𝒥 g := by
  have h := (forcesGap.truth u.trees.1 M g).mpr ⟨p₀,p,f⟩
  obtain ⟨_,v,r⟩ := u.pre.2.2 g
  have t := (u.trees.missing g v).mp h
  refine ⟨h,t,?_,?_⟩
  · intro z e
    obtain ⟨k,o,l,c⟩ := r z e
    refine ⟨k,o,l,fun i j => ?_⟩
    obtain ⟨Y,q,s,d₀⟩ := c _ j
    exact ⟨Y,q,s,(u.trees.missing g d₀).mp h⟩
  intro N η m
  have x := t.2.2.1
  have y := t.2.2.2.1
  exact ⟨mt (u.first.invariant (checkInclusion M g) η m x y).mp
    (v.refutes.mp t.2.2.2.2.1),mt (u.second.invariant (checkInclusion M g) η m x y).mp
      (v.refutes.mp t.2.2.2.2.2)⟩

end IU13B2.Dyadic.InternalTree.Loom
