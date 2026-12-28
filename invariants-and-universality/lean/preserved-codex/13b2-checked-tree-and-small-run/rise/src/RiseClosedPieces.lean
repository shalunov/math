import RiseContinuous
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

def Piece (V : ZFCModel.{0}) (o c r j x : V.obj) :=
  ∀ n l, V.mem n o → V.mem l o → ¬ V.mem n j → ¬ V.mem l n →
    ∀ v w, Out V o c r n x v → Out V o c r l x w → MatchesWord V w v n

theorem piece_def (V : ZFCModel.{0}) (o c r j x : Nat) :
    V.D (fun s => Piece V (s o) (s c) (s r) (s j) (s x)) := by
  unfold Piece MatchesWord
  repeat first | apply dOut | apply ZFCModel.D.every | apply ZFCModel.D.iff | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.atom

theorem sub_of_ge (m : V.mem n V.omega) (u : V.mem l V.omega) (b : ¬ V.mem l n) : V.sub n l := by
  rcases V.omega_ord.2.2 _ _ m u with rfl|h|h
  · exact refl _
  · exact left u h
  exact (b h).elim

theorem closed_piece (s : Series V r) (d : ¬ Piece V V.omega (C V) r j x) :
    ∃ k, V.mem k V.omega ∧ ∀ y, MatchesWord V x y k → ¬ Piece V V.omega (C V) r j y := by
  unfold Piece at d
  push Not at d
  obtain ⟨n,l,m,u,b,a,v,w,p,q,z⟩ := d
  obtain ⟨_,f,t⟩ := s _ m
  obtain ⟨_,g,h⟩ := s _ u
  obtain ⟨_,k,i,e⟩ := InternalTree.larger f g
  refine ⟨_,k,?_⟩
  intro y c r'
  exact z (r' _ _ m u b a _ _ (term_local t p (fun _ a => c _ (i _ a)))
    (term_local h q (fun _ a => c _ (e _ a))))

theorem in_piece (j₀ : V.mem j V.omega) (h : Rate V r x y j) : Piece V V.omega (C V) r j x := by
  intro n l m u b a v w p q i t
  have d : ¬ V.mem l j := fun e => b (by
    rcases V.omega_ord.2.2 _ _ m u with rfl|z|z
    · exact e
    · exact left j₀ e _ z
    exact (a z).elim)
  exact (h _ u d _ q _ (sub_of_ge m u a _ t)).symm.trans (h _ m b _ p _ t)

end IU13B2.Dyadic.InternalTree.Rise
