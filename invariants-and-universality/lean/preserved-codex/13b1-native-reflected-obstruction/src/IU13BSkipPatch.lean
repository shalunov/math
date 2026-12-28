import IU13BSkipCompiled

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
variable {d₀' : Nat} {ρ₁ : Δ → Nat → V.obj} {σ₁ : Δ → Γ}

def BPair (V : ZFCModel.{0}) (P : V.obj → V.obj → Prop) :=
  ∀ X Y, Register V X → Register V Y → Rise.Event V (fun r => P (X r) (Y r))

theorem Two.patch {P₀ Q₀ R₀ : V.obj → V.obj → Prop}
    (v : Two V R₀) (h : BPair V P₀) (b : BPair V Q₀) (bit : Prop) :
    Two V (fun x y => (P₀ x y ∧ (Q₀ x y ↔ bit)) ∨ (¬P₀ x y ∧ R₀ x y)) := by
  obtain ⟨f,p,e⟩ := v
  refine ⟨fun x y z w => (P₀ x y ∧ (Q₀ x y ↔ bit)) ∨ (¬P₀ x y ∧ f x y z w),?_,?_⟩
  · intro X Y Z W a c d g
    have t := h X Y a c
    have u := b X Y a c
    have k := constant_event V bit
    have l := (u.imp k).both (k.imp u)
    have w := p X Y Z W a c d g
    refine ((t.both l).neg.imp (t.neg.both w)).agree fun r _ => ?_
    rw [←or_iff_not_imp_left]
    exact or_congr (and_congr_right fun _ =>
      ⟨fun q => ⟨q.1,q.2⟩,fun q => ⟨q.mp,q.mpr⟩⟩) Iff.rfl
  intro x y hx hy
  by_cases w : P₀ x y
  · simp only [w,true_and,not_true,false_and,or_false]
    exact ⟨fun i => ⟨_,hx,fun _ _ => i⟩, fun ⟨_,_,i⟩ => i _ hx⟩
  simp only [w,false_and,not_false_eq_true,true_and,false_or]
  exact e x y hx hy

end IU13B1.Skipped
