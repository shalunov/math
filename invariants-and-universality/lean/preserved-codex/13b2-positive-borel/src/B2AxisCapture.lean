import B2OriginalAxis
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

theorem pairedAxis.sections (t : pairedAxis V π κ γ ξ T U P Q) (x y : V.obj) :
    levelTree V ξ (sectionLevels V P x y) ∧ levelTree V ξ (sectionLevels V Q x y) := by
  obtain ⟨_,_,⟨_,_,_,p,q⟩,r⟩ := t
  exact ⟨p.levels x (r y).1 (r y).2,q.levels x (r y).2 (r y).1⟩

theorem pairedAxis.cover (t : pairedAxis V π κ γ ξ T U P Q)
    (s : V.sub V.omegaOne κ) (x y : V.obj) :
    (ordinalProjection V ξ P x y ∨ ordinalProjection V ξ Q x y) ↔
      ordinalProjection V γ T V.empty y ∨ ordinalProjection V γ U V.empty y := by
  rw [(t.read s x y).1,(t.read s x y).2]
  by_cases e : relationWF V V.omega π x
  · simp [e]
  simp [e,or_comm]

structure axisPacket (M : Presentation O) (R π κ γ ξ T U P Q : V.obj) : Prop where
  ground : pairedAxis V π κ γ ξ T U P Q
  inner : signedTrees V R γ T U
  outer : signedTrees V R ξ P Q
  image : ∀ {N : ZFCModel.{0}} (j : Inclusion V N),
    pairedAxis N (j.j π) (j.j κ) (j.j γ) (j.j ξ) (j.j T) (j.j U) (j.j P) (j.j Q)
  bounds : ∀ {S : Set V.obj} (g : Generic O S),
    (extension M g).sub (extension M g).omegaOne (check M g κ)

theorem comparisonPacket.axes (t : comparisonPacket M R γ T U d e K L B β X Z 𝒥)
    (a : comparisonAxis V π R) : ∃ κ ξ P Q, axisPacket M R π κ γ ξ T U P Q := by
  obtain ⟨κ,_,s,z⟩ := uniform_rank_height M
  obtain ⟨ξ,D₀,D₁,o,c⟩ := twinBank.make V κ γ
  obtain ⟨P,p⟩ := axisTree.make V π κ γ ξ D₀ D₁ T U
  obtain ⟨Q,q⟩ := axisTree.make V π κ γ ξ D₀ D₁ U T
  have u : pairedAxis V π κ γ ξ T U P Q := ⟨o,a.1,⟨D₀,D₁,c,p,q⟩,t.ground V.empty⟩
  refine ⟨κ,ξ,P,Q,u,t.trees.1,u.signed s a t.trees.1,?_,z⟩
  intro N j
  exact ⟨ord_image j o,rank_grid j a.1,⟨_,_,c.image j,p.image j,q.image j⟩,t.images j N.empty⟩

theorem axisPacket.any_first (a : axisPacket M R π κ γ ξ T U P Q)
    (g : Generic O S) (x : (extension M g).obj) (h : real V y) :
    ordinalProjection (extension M g) (check M g ξ) (check M g P) x (check M g y) ∨
    ordinalProjection (extension M g) (check M g ξ) (check M g Q) x (check M g y) := by
  let j := checkInclusion M g
  apply ((a.image j).cover (a.bounds g) x (j.j y)).mpr
  rw [← j.zero]
  have r := digit_is_real (V := V) V.laws.infinity.1.1
  by_cases z : V.atPair R V.empty y
  · exact .inl (ordinalProjection.up j ((a.inner.positive _ _ r h).mpr z))
  exact .inr (ordinalProjection.up j ((a.inner.negative _ _ r h).mpr z))

end IU13B2.Dyadic.InternalTree.Loom
