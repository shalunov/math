import RiseThree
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

def InputRows (V : ZFCModel.{0}) (o I a X Z x y : V.obj) :=
  ∃ b i n, V.mem b a ∧ V.mem i I ∧ V.mem n I ∧
    RowReal V o X b i x ∧ RowReal V o X b n y ∧ Cell3 V Z b i n

def OutputRows (V : ZFCModel.{0}) (o I a X Y x y : V.obj) :=
  ∃ b i, V.mem b a ∧ V.mem i I ∧ RowReal V o X b i x ∧ RowReal V o Y b i y

theorem decoded_graphs (V : ZFCModel.{0}) (a X Y Z : V.obj) :
    ∃ A F, V.Rel (C V) (C V) A (InputRows V V.omega V.omegaOne a X Z) ∧
      V.Rel (C V) (C V) F (OutputRows V V.omega V.omegaOne a X Y) := by
  obtain ⟨A,h⟩ := V.relate (C V) (C V) (push V.omega (push V.omegaOne (push a (push X (V.env Z)))))
    (fun s => InputRows V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (by unfold InputRows RowReal
        repeat first | apply dCell3 | apply ZFCModel.D.some | apply ZFCModel.D.every | apply ZFCModel.D.atom | apply ZFCModel.D.iff | apply ZFCModel.D.imp | apply ZFCModel.D.both)
  obtain ⟨F,f⟩ := V.relate (C V) (C V) (push V.omega (push V.omegaOne (push a (push X (V.env Y)))))
    (fun s => OutputRows V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (by unfold OutputRows RowReal
        repeat first | apply dCell3 | apply ZFCModel.D.some | apply ZFCModel.D.every | apply ZFCModel.D.atom | apply ZFCModel.D.iff | apply ZFCModel.D.imp | apply ZFCModel.D.both)
  exact ⟨_,_,h,f⟩

def CellsAgree {V K E : ZFCModel.{0}} (u : Inclusion V K) (v : Inclusion V E)
    (a I : V.obj) (X : K.obj) (Y : E.obj) :=
  ∀ b i n, V.mem b a → V.mem i V.omegaOne → V.mem n I →
    (Cell3 K X (u.j b) (u.j i) (u.j n) ↔ Cell3 E Y (v.j b) (v.j i) (v.j n))

theorem cell_agreement {I Z : V.obj} {X : K'.obj} {Y : E'.obj}
    (s : V.Product V.omegaOne I Z)
    (d : ∀ b, V.mem b a → ∀ p, V.mem p Z →
      (K'.atPair X (ι'.j b) (ι'.j p) ↔ E'.atPair Y (ν'.j b) (ν'.j p))) :
    CellsAgree ι' ν' a I X Y := by
  intro b i n h l m
  unfold Cell3
  rw [←ι'.ordered,←ν'.ordered]
  exact d b h _ ((product_entry s _ _).mpr ⟨l,m⟩)

end IU13B2.Dyadic.InternalTree.Rise
