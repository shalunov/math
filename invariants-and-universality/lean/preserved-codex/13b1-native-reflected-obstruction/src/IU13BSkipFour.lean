import IU13BSkipOverwrite

namespace IU13B1.Skipped
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

open IU13B1.HullDecisions IU13B1.Motion
variable {A₀ : Stock V} {C' a' p' q' : V.obj}

open IU13B.ModelBT.Wadge.Rank
variable {A₂ B₂ C₂ D₂ X₂ Y₂ t₂ U₂ P₂ L₂ T₂ : W'.obj} {e : Inclusion V W'}

variable {g : V.obj}

variable {Γ Δ : Type} {ρ₀ : Γ → Nat → V.obj}
variable {U₀ V₀ W₀ : Γ → V.obj → Prop} {I₀ J₁ K₀ : Γ → V.obj}

def Two (V : ZFCModel.{0}) (P : V.obj → V.obj → Prop) :=
  ∃ h : V.obj → V.obj → V.obj → V.obj → Prop,
    (∀ X Y Z W, Register V X → Register V Y → Register V Z → Register V W →
      Rise.Event V (fun r => h (X r) (Y r) (Z r) (W r))) ∧
    ∀ x y, real V x → real V y → (P x y ↔ ∃ z, real V z ∧ ∀ w, real V w → h x y z w)

theorem two_project (p : Grid V π) (h : Two V (V.atPair A)) : SigmaTwo V A := by
  obtain ⟨t,b,k⟩ := h
  obtain ⟨F,a,u⟩ := unpack_registers V π
  refine project p (b _ _ _ _ (a V.empty) (a V.one) (a V.two) (a (V.succ V.two))).neg ?_
  intro x y hx hy
  rw [k x y hx hy]
  refine exists_congr fun z => and_congr_right fun hz => ?_
  have d (r) (hr : real V r) (e : Inputs V π x y z r) :
      F V.empty r = x ∧ F V.one r = y ∧ F V.two r = z :=
    ⟨u _ _ _ hx hr (fun n m => (e _ m).1),u _ _ _ hy hr (fun n m => (e _ m).2.1),
      u _ _ _ hz hr (fun n m => (e _ m).2.2)⟩
  constructor
  · intro h r hr e v
    obtain ⟨d₀,d₁,d₂⟩ := d r hr e
    apply v
    rw [d₀,d₁,d₂]
    exact h _ ((a _).1 r)
  intro h w hw
  obtain ⟨r,hr,e,j⟩ := four_rows p x y z w
  obtain ⟨d₀,d₁,d₂⟩ := d r hr e
  have z₀ := Classical.byContradiction (h _ hr e)
  rw [d₀,d₁,d₂,u _ _ _ hw hr j] at z₀
  exact z₀

theorem dual_project {P : V.obj → V.obj → Prop} (p : Grid V π)
    (h : Two V P) (j : ∀ x y, real V x → real V y → (V.atPair A x y ↔ P x y)) :
    SigmaTwo V A := by
  obtain ⟨t,l,s⟩ := h
  exact two_project p ⟨t,l,fun _ _ hx hy => (j _ _ hx hy).trans (s _ _ hx hy)⟩

end IU13B1.Skipped
