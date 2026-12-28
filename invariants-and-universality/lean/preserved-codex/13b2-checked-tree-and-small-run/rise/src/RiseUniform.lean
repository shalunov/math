import RiseClosedPieces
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

theorem on_piece (s : Series V r) (u : V.mem j V.omega) (z : Piece V V.omega (C V) r j x)
    (m : V.Map f (C V) (C V)) (h : ReadsBits V V.omega (C V) r j f) (b : V.mem x (C V)) :
    Rate V r x (V.app f x) j := by
  intro i a d v e n q
  have t := small a _ q
  obtain ⟨k,l,p,l',y,_⟩ := when_term u t
  obtain ⟨_,c,r'⟩ := s _ l
  obtain ⟨w,o,_⟩ := term_total r' c x
  apply ((h _ _ (m.2 _ b).2 _ t).trans (bit_at s u t y o)).trans
  by_cases g : V.mem k i
  · exact (z _ _ l a l' (fun r => not_self (left a g _ r)) _ _ o e _ p).symm
  exact z _ _ a l d g _ _ e o _ q

def Converges (V : ZFCModel.{0}) (o c r x y : V.obj) :=
  ∀ n, V.mem n o → ∃ k, V.mem k o ∧ ∀ i, V.mem i o → ¬ V.mem i k →
    ∀ v, Out V o c r i x v → (V.mem n y ↔ V.mem n v)

theorem converges_def (V : ZFCModel.{0}) (o c r x y : Nat) :
    V.D (fun s => Converges V (s o) (s c) (s r) (s x) (s y)) := by
  unfold Converges
  repeat first | apply dOut | apply ZFCModel.D.every | apply ZFCModel.D.some | apply ZFCModel.D.iff | apply ZFCModel.D.both | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.atom

theorem rate_limit (j₀ : V.mem j V.omega) (p : Rate V r x y j) :
    Converges V V.omega (C V) r x y := by
  intro n t
  obtain ⟨k,d,e,w,_⟩ := when_term j₀ t
  refine ⟨k,d,?_⟩
  intro i a h v u
  have z : ¬ V.mem i j := fun q => h (sub_of_ge j₀ d w _ q)
  exact p _ a z _ u _ (sub_of_ge d a h _ e)

theorem limit_unique (s : Series V r) (b : V.mem y (C V)) (c : V.mem z (C V))
    (h : Converges V V.omega (C V) r x y) (k : Converges V V.omega (C V) r x z) : y = z := by
  apply V.laws.ext
  intro n
  by_cases q : V.mem n V.omega
  · obtain ⟨_,t,u⟩ := h _ q
    obtain ⟨_,a,v⟩ := k _ q
    obtain ⟨i,i₀,p,w⟩ := InternalTree.larger t a
    obtain ⟨_,e,r'⟩ := s _ i₀
    obtain ⟨_,d,_⟩ := term_total r' e x
    exact (u _ i₀ (fun l => not_self (p _ l)) _ d).trans (v _ i₀ (fun l => not_self (w _ l)) _ d).symm
  exact iff_of_false (fun t => q (((V.laws.power_spec _ _).mp b) _ t))
    (fun t => q (((V.laws.power_spec _ _).mp c) _ t))

end IU13B2.Dyadic.InternalTree.Rise
