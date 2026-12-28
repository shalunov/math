import RiseDenseEquivalence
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


theorem onto_holds (j : Inclusion V W') (t : Function.Surjective j.j) (φ : Formula)
    (s : Nat → V.obj) : φ.holds V.mem s ↔ φ.holds W'.mem (j.j ∘ s) := by
  induction φ generalizing s with
  | eq i k => exact ⟨fun h => congrArg j.j h,j.inj _ _⟩
  | mem i k => exact (j.mem _ _).symm
  | bot => exact Iff.rfl
  | imp p q l r => exact imp_congr (l s) (r s)
  | all p ih =>
    have v (x : V.obj) : p.holds V.mem (push x s) ↔
        p.holds W'.mem (push (j.j x) (j.j ∘ s)) := by
      have a : j.j ∘ push x s = push (j.j x) (j.j ∘ s) := by funext i; cases i <;> rfl
      exact (ih _).trans (by rw [a])
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := t y
      exact (v x).mp (h x)
    exact fun h x => (v x).mpr (h _)

theorem same_theory {O' : IU11121.Forcing.Order V.toSets} {G' : Set V.obj}
    {N : Presentation O'} {h : Generic O' G'} {M : Presentation O} {g : Generic O G}
    (z : SameExtension N h M g) (φ : Formula) (s : Nat → V.obj) :
    φ.holds (extension N h).mem ((checkInclusion N h).j ∘ s) ↔
      φ.holds (extension M g).mem ((checkInclusion M g).j ∘ s) := by
  obtain ⟨j,u,t,_⟩ := z
  rw [onto_holds j u]
  exact Iff.of_eq (congrArg (φ.holds (extension M g).mem) (funext fun _ => t _))

theorem small_presentation (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V) :
    ∃ X, ∃ d : DenseOn V P L X,
      let o := sys.iter.orderOn
      let O' := internalOrder (restricted_order o d)
      let N := Cross.graph (restricted_order o d)
      V.AtMost N.carrier V.omegaTwo ∧
        (∀ {G} (g : Generic (internalOrder o) G), ∃ h : Generic O' (segment V G X),
          Up V P L (segment V G X) = G ∧ SameExtension N h (Cross.graph o) g) ∧
        ∀ {I} (h : Generic O' I), ∃ g : Generic (internalOrder o) (Up V P L I),
          segment V (Up V P L I) X = I ∧ SameExtension N h (Cross.graph o) g := by
  obtain ⟨X,d,t⟩ := dense_size sys hc
  refine ⟨X,d,?_⟩
  intro o O' N
  have k : N.carrier = X := graph_carrier _
  refine ⟨k.symm ▸ t,?_,?_⟩
  · intro G g
    obtain ⟨h,l⟩ := dense_segment o d g
    exact ⟨h,l,same_extension o d _ g _ h⟩
  intro I h
  obtain ⟨g,y⟩ := dense_up o d h
  refine ⟨g,y,?_⟩
  have a : Generic O' (segment V (Up V P L I) X) := y.symm ▸ h
  have b := same_extension o d (Cross.graph o) g N a
  have lift (J : Set V.obj) (s : J = I) (r : Generic O' J)
      (e : SameExtension N r (Cross.graph o) g) : SameExtension N h (Cross.graph o) g := by
    subst J
    exact e
  exact lift _ y a b

end IU13B2.Dyadic.InternalTree.Rise
