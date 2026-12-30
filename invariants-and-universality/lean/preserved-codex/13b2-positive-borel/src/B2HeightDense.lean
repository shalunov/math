import B2HeightGround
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

def blankSection (M : Presentation O) (γ T a b p : V.obj) :=
  ∀ {S' : Set V.obj} (g' : Generic O S'), p ∈ S' →
    let E := extension M g'
    let j := check M g'
    levelTree E (j γ) (sectionLevels E (j T) (g'.name a) (g'.name b)) ∧
      ¬ordinalProjection E (j γ) (j T) (g'.name a) (g'.name b)

theorem rankColor.dense [Countable V.obj] (h : rankColor M γ T a b w D)
    (u : V.mem i V.omega) (m : V.Map w i γ) (z : blankSection M γ T a b p)
    (l : IU11121.Forcing.Refines O q p) :
    ∃ r, IU11121.Forcing.Refines O r q ∧ V.mem r D := by
  obtain ⟨_,g,d⟩ := generate O l.1
  obtain ⟨e,y⟩ := z g (g.weaker _ d _ l)
  let j := checkInclusion M g
  obtain ⟨_,k⟩ := admitsHeight.obtain e y ((rank_nat j).mpr u) (lift_map j m)
  obtain ⟨α,f⟩ := leastHeight.obtain k
  obtain ⟨β,_,rfl⟩ := sharp_original_no_new_ordinals M g α f.1.ord
  obtain ⟨r,t,s₁⟩ := (settles.truth M g).mp f
  obtain ⟨v,_,r₁,r₂⟩ := g.directed _ d _ t
  exact ⟨v,r₁,(h _).mpr ⟨r₁.1,β,s₁.down r₂⟩⟩

theorem comparisonPacket.blanks (c : comparisonPacket M R γ T U d e K L B β X Z 𝒥)
    (h : forcesGap M γ T U a b p) :
    blankSection M γ T a b p ∧ blankSection M γ U a b p := by
  constructor
  · intro S' g' v
    exact ⟨(c.images (checkInclusion M g') _ _).1,
      ((forcesGap.truth c.trees.1 M g').mpr ⟨_,v,h⟩).2.2.2.1⟩
  intro S' g' v
  exact ⟨(c.images (checkInclusion M g') _ _).2,
    ((forcesGap.truth c.trees.1 M g').mpr ⟨_,v,h⟩).2.2.2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
