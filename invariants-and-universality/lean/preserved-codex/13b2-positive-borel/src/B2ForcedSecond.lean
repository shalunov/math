import B2OneAxisGap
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

theorem forcedEmpty (M : Presentation O) (g : Generic O S) :
    g.name (oldLabel M V.empty) = (extension M g).empty :=
  (oldLabel.value M g V.empty).trans (checkInclusion M g).zero

def secondChallenge (M : Presentation O) (γ T U d e K L B X : V.obj)
    (J : V.obj → Prop) (S : Set V.obj) :=
  ∃ p ∈ S, ∃ b, V.mem b X ∧ forcesGap M γ T U (oldLabel M V.empty) b p ∧
    (∀ {S' : Set V.obj} (g' : Generic O S'), p ∈ S' →
      sameChallenge M γ T U d e K L B X (oldLabel M V.empty) b J g') ∧
    ∀ q, IU11121.Forcing.Refines O q p →
      ∃ r s, bitFork M q b r s ∧ forcesGap M γ T U (oldLabel M V.empty) b r ∧
        forcesGap M γ T U (oldLabel M V.empty) b s ∧
        ¬∃ t, IU11121.Forcing.Refines O t r ∧ IU11121.Forcing.Refines O t s

theorem comparisonPacket.at_zero [Countable V.obj]
    (u : comparisonPacket M R γ T U d e K L B β X Z 𝒥) (g : Generic O S) :
    (∃ y, freshGap (checkInclusion M g) γ T U (extension M g).empty y) ↔
      secondChallenge M γ T U d e K L B X 𝒥 S := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨b,t,rfl⟩ := (u.pre.1.allNames g).2.2.2.2.2.1 _ h.2.1
    rw [← forcedEmpty M g] at h
    obtain ⟨p,l,w⟩ := (forcesGap.truth u.trees.1 M g).mp h
    refine ⟨p,l,b,t,w,fun {_} g' lp => u.challenge w g' lp,?_⟩
    intro q z
    have a := w.down z
    obtain ⟨_,g',r⟩ := generate O z.1
    have n := (forcesGap.truth u.trees.1 M g').mpr ⟨q,r,a⟩
    rw [forcedEmpty M g'] at n
    obtain ⟨i,j,_,c⟩ := n.split_second r
    exact ⟨i,j,c,a.down c.1,a.down c.2.1,c.separate⟩
  rintro ⟨p,l,b,_,w,_⟩
  exact ⟨g.name b,by rw [← forcedEmpty M g]; exact (forcesGap.truth u.trees.1 M g).mpr ⟨p,l,w⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
