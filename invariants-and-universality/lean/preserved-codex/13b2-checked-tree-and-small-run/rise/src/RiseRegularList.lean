import RiseJointList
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

theorem regular_list (s : StageList V Y R H L) :
    ∃ D U, V.Map D V.omegaTwo U ∧ StageList V Y R H D := by
  obtain ⟨S,k⟩ := V.map_space V.omegaOne (C V)
  obtain ⟨_,d⟩ := V.relate V.omegaTwo S
    (push Y (push R (push H (push V.omega (push V.omegaOne (V.env (C V)))))))
    (fun t => Lists V (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 0) (t 1))
    (by unfold Lists Appeared; int16410)
  change V.Rel V.omegaTwo S _ (Lists V Y R H V.omega V.omegaOne (C V)) at d
  obtain ⟨A,m,l⟩ := select d (fun _ i => ⟨_,(k _).mpr (s _ i).1,(s _ i).2⟩)
  exact ⟨A,S,m,fun _ i => ⟨(k _).mp (m.2 _ i).1,l _ i⟩⟩

def Cell3 (V : ZFCModel.{0}) (X a i n : V.obj) := V.atPair X a (V.ordered i n)

def RowReal (V : ZFCModel.{0}) (o X a i x : V.obj) :=
  ∀ n, V.mem n o → (V.mem n x ↔ Cell3 V X a i n)

def ThreeTables (V : ZFCModel.{0}) (D A F X Y Z : V.obj) :=
  ∀ b i, V.mem b V.omegaTwo → V.mem i V.omegaOne →
    let f := V.app D b
    let x := V.app f i
    RowReal V V.omega X b i x ∧ RowReal V V.omega Y b i (V.app F x) ∧
      ∀ j, V.mem j V.omegaOne → (Cell3 V Z b i j ↔ V.atPair A x (V.app f j))

theorem dCell3 (V : ZFCModel.{0}) (X a i n : Nat) :
    V.D (fun s => Cell3 V (s X) (s a) (s i) (s n)) := by
  have h : V.D (fun s => ∃ y, y = V.ordered (s i) (s n) ∧ V.atPair (s X) (s a) y) := by int16410
  exact h.congr (fun _ => ⟨fun ⟨_,rfl,m⟩ => m,fun m => ⟨_,rfl,m⟩⟩)

end IU13B2.Dyadic.InternalTree.Rise
