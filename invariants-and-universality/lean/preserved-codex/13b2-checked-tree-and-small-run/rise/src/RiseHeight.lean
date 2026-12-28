import RisePairCodes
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


theorem prep_height (g : Generic (first V) G)
    (o : V.Ordinal δ) (i : V.mem V.omega δ)
    (strong : ∀ a, V.mem a δ → ∃ b, V.mem b δ ∧ V.AtMost (V.power a) b) :
    (Ext g).mem (Ext g).omegaTwo (ck g δ) := by
  obtain ⟨T,t⟩ := V.cartesian V.omegaOne (pres V).carrier
  obtain ⟨_,i₁,b₁⟩ := strong _ i
  obtain ⟨_,i₂,b₂⟩ := strong _ i₁
  obtain ⟨_,i₃,b₃⟩ := strong _ i₂
  obtain ⟨_,i₄,b₄⟩ := strong _ i₃
  obtain ⟨_,i₅,b₅⟩ := strong _ i₄
  obtain ⟨_,i₆,b₆⟩ := strong _ i₅
  obtain ⟨_,i₇,b₇⟩ := strong _ i₆
  obtain ⟨a,i₈,b₈⟩ := strong _ i₇
  have h₂ := trans (power_mono b₁) b₂
  have h₃ := trans (power_mono h₂) b₃
  have h₄ := trans (power_mono h₃) b₄
  have h₅ := trans (power_mono h₄) b₅
  have h₆ := trans (power_mono h₅) b₆
  have h₇ := trans (power_mono (trans (prep_pairs t) h₆)) b₇
  have h₈ := trans (power_mono h₇) b₈
  let e := checkInclusion (pres V) g
  let E := Ext g
  have r (x) (k : V.mem x δ) : E.mem (e.j x) (e.j δ) := (e.mem _ _).mpr k
  have l := ordinal_up e o
  rcases ord_compare (ordinal_up e (ord_mem o i₈)) E.laws.omegaTwo_spec.1.1 with y|y
  · rcases ord_compare E.laws.omegaTwo_spec.1.1 (ordinal_up e (ord_mem o i₈)) with z|z
    · have w := E.laws.ext (e.j a) E.omegaTwo fun _ => ⟨z _,y _⟩
      exact w ▸ r _ i₈
    exact l.1 _ (r _ i₈) _ z
  have u := ordinal_small y
  have v : e.j V.omegaOne = E.omegaOne := collapse_one g
  rw [←v] at u
  exact (diagonal_bound V (V.power T) (value_bound (pres V) g t (trans (lift_bound e h₈) u))).elim

end IU13B2.Dyadic.InternalTree.Rise
