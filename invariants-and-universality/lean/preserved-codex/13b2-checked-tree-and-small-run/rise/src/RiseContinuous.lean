import RiseDiagonal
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

def ReadsBits (V : ZFCModel.{0}) (o c r j f : V.obj) :=
  ∀ x y, V.atPair f x y → ∀ n, V.mem n o → (V.mem n y ↔ BitAt V o c r j x n)

def ContinuousBits (V : ZFCModel.{0}) (f : V.obj) :=
  V.Map f (C V) (C V) ∧
    ∀ n, V.mem n V.omega → ∃ k, V.mem k V.omega ∧
      ∀ x y, V.mem x (C V) → V.mem y (C V) → MatchesWord V x y k →
        (V.mem n (V.app f x) ↔ V.mem n (V.app f y))

theorem diagonal_map (V : ZFCModel.{0}) (r j : V.obj) :
    ∃ f, V.Map f (C V) (C V) ∧ ReadsBits V V.omega (C V) r j f := by
  obtain ⟨_,d⟩ := V.relate (C V) (C V) (push V.omega (push (C V) (push r (V.env j))))
    (fun s => ∀ n, V.mem n (s 2) → (V.mem n (s 1) ↔ BitAt V (s 2) (s 3) (s 4) (s 5) (s 0) n))
    (by repeat first | apply bit_def | apply ZFCModel.D.every | apply ZFCModel.D.imp | apply ZFCModel.D.iff | apply ZFCModel.D.atom)
  obtain ⟨f,m,h⟩ := select d (by
    intro x _
    obtain ⟨y,k⟩ := V.cut V.omega (push V.omega (push (C V) (push r (push j (V.env x)))))
      (fun s => BitAt V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0)) (by apply bit_def)
    exact ⟨y,(V.laws.power_spec _ _).mpr (fun _ i => ((k _).mp i).1),
      fun _ i => (k _).trans (and_iff_right i)⟩)
  exact ⟨_,m,fun _ _ i => map_at m i ▸ h _ (pair_domain m i).1⟩

theorem continuous (s : Series V r) (q : V.mem j V.omega)
    (m : V.Map f (C V) (C V)) (h : ReadsBits V V.omega (C V) r j f) : ContinuousBits V f := by
  refine ⟨m,?_⟩
  intro n t
  obtain ⟨i,a,_,_,b,_⟩ := when_term q t
  obtain ⟨k,l,u⟩ := s _ a
  refine ⟨_,l,?_⟩
  intro x y p z w
  obtain ⟨v,d,_,_⟩ := term_total u l x
  exact ((h _ _ (m.2 _ p).2 n t).trans (bit_at s q t b d)).trans
    ((h _ _ (m.2 _ z).2 n t).trans (bit_at s q t b (term_local u d w))).symm

theorem tests_list (s : Series V r) :
    ∃ H S, V.Map H V.omega S ∧ ∀ j, V.mem j V.omega →
      ContinuousBits V (V.app H j) ∧ ReadsBits V V.omega (C V) r j (V.app H j) := by
  obtain ⟨S,d⟩ := V.map_space (C V) (C V)
  obtain ⟨_,y⟩ := V.relate V.omega S (push V.omega (push (C V) (V.env r)))
    (fun t => ReadsBits V (t 2) (t 3) (t 4) (t 0) (t 1))
    (by unfold ReadsBits
        repeat first | apply bit_def | apply ZFCModel.D.every | apply ZFCModel.D.imp | apply ZFCModel.D.iff | apply ZFCModel.D.atom | apply ZFCModel.D.atPair)
  obtain ⟨H,m,q⟩ := select y (fun j _ => by
    obtain ⟨_,a,b⟩ := diagonal_map V r j
    exact ⟨_,(d _).mpr a,b⟩)
  exact ⟨_,_,m,fun _ h => ⟨continuous s h ((d _).mp (m.2 _ h).1) (q _ h),q _ h⟩⟩

end IU13B2.Dyadic.InternalTree.Rise
