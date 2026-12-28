import RiseLimitGraph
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

theorem frequent (d : V.Rel V.omega V.omegaOne R (V.atPair R))
    (u : ∀ a, V.mem a V.omegaOne → ∃ j n, V.mem j V.omega ∧ V.mem n V.omegaOne ∧
      V.mem a n ∧ V.atPair R j n) :
    ∃ j, V.mem j V.omega ∧ ∀ a, V.mem a V.omegaOne →
      ∃ n, V.mem n V.omegaOne ∧ V.mem a n ∧ V.atPair R j n := by
  obtain ⟨S,w⟩ := V.cut V.omegaOne (push V.omega (V.env R))
    (fun t => ∃ j, V.mem j (t 1) ∧ V.atPair (t 2) j (t 0)) (by int16410)
  change ∀ n, V.mem n S ↔ V.mem n V.omegaOne ∧ ∃ j, V.mem j V.omega ∧ V.atPair R j n at w
  have r : V.Rel V.omega S R (V.atPair R) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro t m
    obtain ⟨_,_,h,l,rfl⟩ := d.1 _ m
    exact ⟨_,_,h,(w _).mpr ⟨l,_,h,m⟩,rfl⟩
  by_contra n
  push Not at n
  have c : Count V S := by
    apply cover_bound (r := R) (omegaInf V) (refl_bound V V.omega)
    · exact fun _ b => ((w _).mp b).2
    intro j k B e
    obtain ⟨a,a₀,l⟩ := n _ k
    have b : Count V (V.succ a) := add_countable (x := a) (below_one a₀)
      (fun _ v => (V.mem_succ _ _).mp v)
    apply trans (sub_bound _) b
    intro i y
    obtain ⟨z,m⟩ := (e _).mp y
    have p := ((w _).mp z).1
    apply (V.mem_succ _ _).mpr
    rcases V.laws.omegaOne_spec.1.1.2.2 _ _ p a₀ with rfl|t|t
    · exact .inr rfl
    · exact .inl t
    exact (l _ p t m).elim
  obtain ⟨a,a₀,s⟩ := first_bound (fun _ b => ((w _).mp b).1) c
  obtain ⟨j,i,j₀,i₀,p,b⟩ := u _ a₀
  exact not_self (V.laws.omegaOne_spec.1.1.2.1 _ i₀ _ p _ (s _ ((w _).mpr ⟨i₀,j,j₀,b⟩)))

end IU13B2.Dyadic.InternalTree.Rise
