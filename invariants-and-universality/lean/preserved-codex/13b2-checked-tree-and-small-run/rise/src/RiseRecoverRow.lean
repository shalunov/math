import RiseTraceTables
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

theorem read_row (V : ZFCModel.{0}) (X b i : V.obj) :
    ∃ x, V.mem x (C V) ∧ RowReal V V.omega X b i x := by
  obtain ⟨x,h⟩ := V.cut V.omega (push X (push b (V.env i)))
    (fun s => Cell3 V (s 1) (s 2) (s 3) (s 0)) (by apply dCell3)
  exact ⟨x,(V.laws.power_spec _ _).mpr (fun _ m => ((h _).mp m).1),
    fun _ m => (h _).trans (and_iff_right m)⟩

theorem recover_row {X x : K'.obj} {Y y : E'.obj}
    (k : ∀ z, j'.j (ι'.j z) = ν'.j z) (s : CellsAgree ι' ν' a V.omega X Y)
    (b₀ : V.mem b a) (i₀ : V.mem i V.omegaOne)
    (h : RowReal E' E'.omega Y (ν'.j b) (ν'.j i) y)
    (m : K'.mem x (C K')) (n : E'.mem y (C E')) :
    RowReal K' K'.omega X (ι'.j b) (ι'.j i) x ↔ j'.j x = y := by
  have z (w) (t : V.mem w V.omega) :=
    (s _ _ _ b₀ i₀ t).trans (h _ ((digit ν' _).mpr ⟨_,t,rfl⟩)).symm
  constructor
  · intro r
    apply digit_equality ι' ν' j' k m n
    intro w t
    exact (r _ ((digit ι' _).mpr ⟨_,t,rfl⟩)).trans (z _ t)
  rintro r w t
  obtain ⟨u,l,rfl⟩ := (digit ι' _).mp t
  apply Iff.trans _ (z _ l).symm
  rw [←k,←r]
  exact (j'.mem _ _).symm

def Packed {V K E : ZFCModel.{0}} (u : Inclusion V K) (v : Inclusion V E) (j : Inclusion K E)
    (a : V.obj) (X Y Z : K.obj) (D A F : E.obj) :=
  ∀ b i, V.mem b a → V.mem i V.omegaOne →
    let f := E.app D (v.j b)
    let x := E.app f (v.j i)
    (∀ t, K.mem t (C K) → (RowReal K K.omega X (u.j b) (u.j i) t ↔ j.j t = x)) ∧
    (∀ t, K.mem t (C K) → (RowReal K K.omega Y (u.j b) (u.j i) t ↔ j.j t = E.app F x)) ∧
    ∀ n, V.mem n V.omegaOne → (Cell3 K Z (u.j b) (u.j i) (u.j n) ↔ E.atPair A x (E.app f (v.j n)))

end IU13B2.Dyadic.InternalTree.Rise
