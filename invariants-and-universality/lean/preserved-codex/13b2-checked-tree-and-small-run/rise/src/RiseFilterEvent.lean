import RiseScanEvent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


theorem event_up (V : ZFCModel.{0}) (π X Y : V.obj) :
    Event V (fun x => ∀ i, V.mem i x → ∀ j, V.mem j V.omega → V.mem j X →
      Bit V π Y i j → V.mem j x) := by
  obtain ⟨_,u⟩ := V.relate V.omega (C V) (push V.omega (push X (push π (V.env Y))))
    (fun s => V.mem (s 0) (s 1) → ∀ j, V.mem j (s 2) → V.mem j (s 3) →
      Bit V (s 4) (s 5) (s 0) j → V.mem j (s 1)) (by unfold Bit Address; int16410)
  change V.Rel V.omega (C V) _ (fun i x => V.mem i x → ∀ j, V.mem j V.omega →
    V.mem j X → Bit V π Y i j → V.mem j x) at u
  refine (event_all u ?_).agree (fun _ m =>
    ⟨fun h _ a => h _ ((V.laws.power_spec _ _).mp m _ a) a,fun h _ _ => h _⟩)
  intro i _
  obtain ⟨_,w⟩ := V.relate V.omega (C V) (push X (push π (push Y (V.env i))))
    (fun s => V.mem (s 0) (s 2) → Bit V (s 3) (s 4) (s 5) (s 0) → V.mem (s 0) (s 1))
    (by unfold Bit Address; int16410)
  change V.Rel V.omega (C V) _ (fun j x => V.mem j X → Bit V π Y i j → V.mem j x) at w
  exact (bit_event V i).imp (event_all w fun j _ =>
    (constant_event V _).imp ((constant_event V _).imp (bit_event V j)))

theorem event_directed (V : ZFCModel.{0}) (π Y : V.obj) :
    Event V (fun x => ∀ i, V.mem i x → ∀ j, V.mem j x →
      ∃ k, V.mem k x ∧ Bit V π Y k i ∧ Bit V π Y k j) := by
  obtain ⟨_,u⟩ := V.relate V.omega (C V) (push π (V.env Y))
    (fun s => V.mem (s 0) (s 1) → ∀ j, V.mem j (s 1) →
      ∃ k, V.mem k (s 1) ∧ Bit V (s 2) (s 3) k (s 0) ∧ Bit V (s 2) (s 3) k j)
    (by unfold Bit Address; int16410)
  change V.Rel V.omega (C V) _ (fun i x => V.mem i x → ∀ j, V.mem j x →
      ∃ k, V.mem k x ∧ Bit V π Y k i ∧ Bit V π Y k j) at u
  refine (event_all u ?_).agree (fun _ m =>
    ⟨fun h _ a => h _ ((V.laws.power_spec _ _).mp m _ a) a,fun h _ _ => h _⟩)
  intro i _
  apply (bit_event V i).imp
  obtain ⟨_,w⟩ := V.relate V.omega (C V) (push π (push Y (V.env i)))
    (fun s => V.mem (s 0) (s 1) → ∃ k, V.mem k (s 1) ∧
      Bit V (s 2) (s 3) k (s 4) ∧ Bit V (s 2) (s 3) k (s 0))
    (by unfold Bit Address; int16410)
  change V.Rel V.omega (C V) _ (fun j x => V.mem j x →
    ∃ k, V.mem k x ∧ Bit V π Y k i ∧ Bit V π Y k j) at w
  refine (event_all w ?_).agree (fun _ m =>
    ⟨fun h _ a => h _ ((V.laws.power_spec _ _).mp m _ a) a,fun h _ _ => h _⟩)
  intro j _
  apply (bit_event V j).imp
  exact event_hit (V := V) (fun k => Bit V π Y k i ∧ Bit V π Y k j)
    (V.cut V.omega (push π (push Y (push i (V.env j)))) (fun s =>
      Bit V (s 1) (s 2) (s 0) (s 3) ∧ Bit V (s 1) (s 2) (s 0) (s 4))
      (by unfold Bit Address; int16410))

end IU13B2.Dyadic.InternalTree.Rise
