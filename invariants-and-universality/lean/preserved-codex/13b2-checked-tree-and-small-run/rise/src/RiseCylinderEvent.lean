import RiseTraceEvent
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


theorem event_cylinder (h : BorelDigits V f) (u : V.obj) (m : V.mem k V.omega) :
    Event V (fun x => MatchesWord V (V.app f x) u k) := by
  obtain ⟨_,w⟩ := V.relate V.omega (C V) (push k (push u (V.env f)))
    (fun s => V.mem (s 0) (s 2) →
      ((∃ y, V.atPair (s 4) (s 1) y ∧ V.mem (s 0) y) ↔ V.mem (s 0) (s 3))) (by int16410)
  change V.Rel V.omega (C V) _ (fun i x => V.mem i k →
    ((∃ y, V.atPair f x y ∧ V.mem i y) ↔ V.mem i u)) at w
  have digit (i x) (p : V.mem x (C V)) :
      (∃ y, V.atPair f x y ∧ V.mem i y) ↔ V.mem i (V.app f x) :=
    ⟨fun ⟨_,r,e⟩ => (map_at h.1 r).symm ▸ e,fun r => ⟨_,(h.1.2 _ p).2,r⟩⟩
  refine (event_all w ?_).agree ?_
  · intro i t
    apply (constant_event V _).imp
    have a := (h.2 i t).agree (Q₀ := fun x => ∃ y, V.atPair f x y ∧ V.mem i y)
      (fun _ p => (digit _ _ p).symm)
    have b := constant_event V (V.mem i u)
    exact ((a.imp b).both (b.imp a)).agree fun _ _ => iff_def.symm
  intro x p
  exact ⟨fun r i v => (digit i x p).symm.trans (r _ (V.omega_ord.1 _ m _ v) v),
    fun r i _ v => (digit i x p).trans (r _ v)⟩

def Inside (V : ZFCModel.{0}) (C₀ A k u : V.obj) :=
  ∀ z, V.mem z C₀ → MatchesWord V z u k → V.mem z A

def CylinderHit (V : ZFCModel.{0}) (C₀ A f k u x : V.obj) :=
  Inside V C₀ A k u ∧ ∃ y, V.atPair f x y ∧ MatchesWord V y u k

theorem cylinder_hit (h : BorelDigits V f) (m : V.mem k V.omega) (A u : V.obj) :
    Event V (CylinderHit V (C V) A f k u) := by
  apply ((constant_event V (Inside V (C V) A k u)).both (event_cylinder h u m)).agree
  intro x p
  exact and_congr_right fun _ =>
    ⟨fun z => ⟨_,(h.1.2 _ p).2,z⟩,fun ⟨_,r,b⟩ => (map_at h.1 r).symm ▸ b⟩

end IU13B2.Dyadic.InternalTree.Rise
