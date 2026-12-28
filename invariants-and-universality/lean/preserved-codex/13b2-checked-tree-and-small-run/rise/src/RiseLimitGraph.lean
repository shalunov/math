import RiseUniform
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

def LimitGraph (V : ZFCModel.{0}) (r g : V.obj) :=
  V.Map g (C V) (C V) ∧ ∀ x, V.mem x (C V) →
    Converges V V.omega (C V) r x (V.app g x) ∨
      (V.app g x = V.empty ∧ ¬ ∃ y, V.mem y (C V) ∧ Converges V V.omega (C V) r x y)

theorem limit_graph (V : ZFCModel.{0}) (r : V.obj) : ∃ g, LimitGraph V r g := by
  obtain ⟨_,l⟩ := V.relate (C V) (C V) (push V.omega (push (C V) (push r (V.env V.empty))))
    (fun s => Converges V (s 2) (s 3) (s 4) (s 0) (s 1) ∨
      (s 1 = s 5 ∧ ¬ ∃ y, V.mem y (s 3) ∧ Converges V (s 2) (s 3) (s 4) (s 0) y))
    (by repeat first | apply converges_def | apply ZFCModel.D.some | apply ZFCModel.D.neg | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.atom | apply ZFCModel.D.equal)
  apply select l
  intro x _
  by_cases h : ∃ y, V.mem y (C V) ∧ Converges V V.omega (C V) r x y
  · obtain ⟨y,b,d⟩ := h
    exact ⟨_,b,.inl d⟩
  exact ⟨_,zero_real V,.inr ⟨rfl,h⟩⟩

theorem limit_at (s : Series V r) (h : LimitGraph V r g) (m : V.mem x (C V))
    (n : V.mem y (C V)) (q : V.mem j V.omega) (l : Rate V r x y j) : V.app g x = y :=
  (h.2 _ m).elim (fun d => limit_unique s (h.1.2 _ m).1 n d (rate_limit q l))
    (fun d => (d.2 ⟨_,n,rate_limit q l⟩).elim)

def ContinuousCover (V : ZFCModel.{0}) (r g H : V.obj) :=
  (∃ S, V.Map H V.omega S) ∧ ∀ j, V.mem j V.omega →
    ContinuousBits V (V.app H j) ∧
      (∀ x, ¬Piece V V.omega (C V) r j x → ∃ k, V.mem k V.omega ∧
        ∀ y, MatchesWord V x y k → ¬Piece V V.omega (C V) r j y) ∧
      ∀ x, V.mem x (C V) → Piece V V.omega (C V) r j x →
        V.app (V.app H j) x = V.app g x ∧ Rate V r x (V.app g x) j

theorem continuous_cover (s : Series V r) (h : LimitGraph V r g) :
    ∃ H, ContinuousCover V r g H := by
  obtain ⟨H,_,m,w⟩ := tests_list s
  refine ⟨H,⟨_,m⟩,?_⟩
  intro j d
  obtain ⟨c,z⟩ := w _ d
  refine ⟨c,fun _ p => closed_piece s p,?_⟩
  intro x b l
  have t := on_piece s d l c.1 z b
  have a := limit_at s h b (c.1.2 _ b).1 d t
  exact ⟨a.symm,a.symm ▸ t⟩

end IU13B2.Dyadic.InternalTree.Rise
