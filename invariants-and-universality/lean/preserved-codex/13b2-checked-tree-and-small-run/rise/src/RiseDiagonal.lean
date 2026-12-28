import RiseRate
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

def When (V : ZFCModel.{0}) (j n i : V.obj) :=
  (V.mem n j ∧ i = j) ∨ (¬ V.mem n j ∧ i = V.succ n)

theorem when_term (b : V.mem j V.omega) (t : V.mem n V.omega) :
    ∃ i, V.mem i V.omega ∧ V.mem n i ∧ ¬ V.mem i j ∧ When V j n i ∧
      ∀ k, When V j n k → k = i := by
  by_cases h : V.mem n j
  · exact ⟨_,b,h,fun p => not_self p,.inl ⟨h,rfl⟩,fun _ v =>
      v.elim And.right (fun z => (z.1 h).elim)⟩
  exact ⟨_,V.laws.infinity.1.2 _ t,end_mem V n,
    fun p => h (left b p _ (end_mem V n)),.inr ⟨h,rfl⟩,
    fun _ v => v.elim (fun z => (h z.1).elim) And.right⟩

def BitAt (V : ZFCModel.{0}) (o c r j x n : V.obj) :=
  ∃ i v, When V j n i ∧ Out V o c r i x v ∧ V.mem n v

theorem bit_def (V : ZFCModel.{0}) (o c r j x n : Nat) :
    V.D (fun s => BitAt V (s o) (s c) (s r) (s j) (s x) (s n)) := by
  unfold BitAt When
  repeat first | apply dOut | apply ZFCModel.D.succEq | apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.equal | apply ZFCModel.D.neg | apply ZFCModel.D.atom

theorem one_out (s : Series V r) (m : V.mem i V.omega)
    (h : Out V V.omega (C V) r i x v) (z : Out V V.omega (C V) r i x w) : v = w := by
  obtain ⟨_,k,d⟩ := s _ m
  obtain ⟨_,_,_,l⟩ := term_total d k x
  exact (l _ h).trans (l _ z).symm

theorem bit_at (s : Series V r) (b : V.mem j V.omega) (t : V.mem n V.omega)
    (h : When V j n i) (z : Out V V.omega (C V) r i x v) :
    BitAt V V.omega (C V) r j x n ↔ V.mem n v := by
  obtain ⟨_,d,_,_,_,l⟩ := when_term b t
  obtain rfl := l _ h
  refine ⟨?_,fun m => ⟨_,_,h,z,m⟩⟩
  rintro ⟨_,_,u,e,k⟩
  obtain rfl := l _ u
  exact one_out s d e z ▸ k

end IU13B2.Dyadic.InternalTree.Rise
