import RiseFilterEvent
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


theorem event_valid (V : ZFCModel.{0}) (X : V.obj) :
    Event V (fun x => ∀ i, V.mem i x → V.mem i V.omega ∧ V.mem i X) := by
  obtain ⟨_,h⟩ := V.relate V.omega (C V) (V.env X)
    (fun s => V.mem (s 0) (s 1) → V.mem (s 0) (s 2)) (by int16410)
  change V.Rel V.omega (C V) _ (fun i x => V.mem i x → V.mem i X) at h
  exact (event_all h fun _ _ => (bit_event V _).imp (constant_event V _)).agree
    fun _ m => ⟨fun l _ i => ⟨(V.laws.power_spec _ _).mp m _ i,l _ ((V.laws.power_spec _ _).mp m _ i) i⟩,
      fun l _ _ i => (l _ i).2⟩

theorem event_trace (π r X Y n : V.obj) (m : V.mem d (C V)) :
    Event V (fun x => OnTrace V π d r X Y n (SetOf V x)) := by
  have u : Event V (fun x => (SetOf V x).Nonempty) :=
    (event_hit (V := V) (fun _ => True) ⟨V.omega,fun _ => (and_iff_left trivial).symm⟩).agree
      fun _ _ => ⟨fun ⟨i,k,_⟩ => ⟨i,k⟩,fun ⟨i,k⟩ => ⟨i,k,trivial⟩⟩
  exact (bit_event V n).both ((event_valid V X).both (u.both ((event_up V π X Y).both
    ((event_directed V π Y).both (event_accept π r m)))))

def BorelDigits (V : ZFCModel.{0}) (f : V.obj) :=
  V.Map f (C V) (C V) ∧ ∀ i, V.mem i V.omega → Event V (fun t => V.mem i (V.app f t))

def Scanner (V : ZFCModel.{0}) (π v f : V.obj) :=
  ∀ t, V.mem t (C V) → ∀ i, V.mem i V.omega → (V.mem i (V.app f t) ↔ Scan V π v (SetOf V t) i)

theorem scanner (V : ZFCModel.{0}) (π v : V.obj) :
    ∃ f, BorelDigits V f ∧ Scanner V π v f := by
  obtain ⟨_,h⟩ := V.relate (C V) (C V) (push V.omega (push π (V.env v)))
    (fun s => ∀ i, V.mem i (s 2) → (V.mem i (s 1) ↔
      ∃ j, V.mem j (s 0) ∧ Bit V (s 3) (s 4) i j)) (by unfold Bit Address; int16410)
  change V.Rel (C V) (C V) _ (fun t y =>
    ∀ i, V.mem i V.omega → (V.mem i y ↔ Scan V π v (SetOf V t) i)) at h
  obtain ⟨f,m,d⟩ := select h (fun _ _ => scan_real V π v _)
  exact ⟨f,⟨m,fun _ i => (event_scan V π v _).agree fun _ k => (d _ k _ i).symm⟩,d⟩

end IU13B2.Dyadic.InternalTree.Rise
