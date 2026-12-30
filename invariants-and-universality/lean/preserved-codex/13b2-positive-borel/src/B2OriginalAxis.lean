import B2AxisPrefix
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

def comparisonAxis (V : ZFCModel.{0}) (π R : V.obj) :=
  Grid V π ∧ ∀ x y, real V x → real V y →
    (V.atPair R x y ↔ (relationWF V V.omega π x ↔ V.atPair R V.empty y))

theorem wf_empty (V : ZFCModel.{0}) (π : V.obj) : relationWF V V.omega π V.empty := by
  rintro S _ ⟨i,u⟩
  exact ⟨i,u,fun _ _ ⟨_,m,_⟩ => V.laws.empty_spec _ m⟩

theorem axis_of_game {z : Prop} (d : Grid V π)
    (r : V.Rel (C V) (C V) R (comparisonGame V π A f k z)) : comparisonAxis V π R := by
  refine ⟨d,fun x y a b => ?_⟩
  rw [r.2 x y a b,r.2 V.empty y (digit_is_real V.laws.infinity.1.1) b]
  unfold comparisonGame
  simp only [wf_empty, true_iff]

theorem originalSign.axis (h : originalSign V R) : ∃ π, comparisonAxis V π R := by
  obtain ⟨_,_,_,π,_,_,_,_,_,d,_,_,_,q,_,_,_,_,s⟩ := h
  rcases s with rfl|rfl
  · exact ⟨π,axis_of_game d q.positive.1⟩
  exact ⟨π,axis_of_game d q.negative.1⟩

structure pairedAxis (V : ZFCModel.{0}) (π κ γ ξ T U P Q : V.obj) : Prop where
  ordinal : V.Ordinal ξ
  grid : Grid V π
  codec : ∃ D₀ D₁, twinBank V κ γ ξ D₀ D₁ ∧ axisTree V π κ γ ξ D₀ D₁ T U P ∧
    axisTree V π κ γ ξ D₀ D₁ U T Q
  levels : ∀ y, levelTree V γ (sectionLevels V T V.empty y) ∧
    levelTree V γ (sectionLevels V U V.empty y)

theorem pairedAxis.read (t : pairedAxis V π κ γ ξ T U P Q) (s : V.sub V.omegaOne κ) (x y : V.obj) :
    (ordinalProjection V ξ P x y ↔
      (relationWF V V.omega π x ∧ ordinalProjection V γ T V.empty y) ∨
      (¬relationWF V V.omega π x ∧ ordinalProjection V γ U V.empty y)) ∧
    (ordinalProjection V ξ Q x y ↔
      (relationWF V V.omega π x ∧ ordinalProjection V γ U V.empty y) ∨
      (¬relationWF V V.omega π x ∧ ordinalProjection V γ T V.empty y)) := by
  obtain ⟨_,d,⟨_,_,b,p,q⟩,r⟩ := t
  obtain ⟨l,w⟩ := r y
  exact ⟨p.read d b s l w,q.read d b s w l⟩

theorem pairedAxis.signed (t : pairedAxis V π κ γ ξ T U P Q) (s : V.sub V.omegaOne κ)
    (v : comparisonAxis V π R) (h : signedTrees V R γ T U) : signedTrees V R ξ P Q := by
  have a := digit_is_real (V := V) V.laws.infinity.1.1
  refine ⟨t.ordinal,?_,?_⟩
  · intro x y i j
    rw [(t.read s x y).1,h.positive _ _ a j,h.negative _ _ a j,v.2 x y i j]
    by_cases e : relationWF V V.omega π x <;> simp [e]
  intro x y i j
  rw [(t.read s x y).2,h.positive _ _ a j,h.negative _ _ a j,v.2 x y i j]
  by_cases e : relationWF V V.omega π x <;> simp [e]

end IU13B2.Dyadic.InternalTree.Loom
