import RiseCoverMatch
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

def RealizedSeries (V : ZFCModel.{0}) (f r g H : V.obj) :=
  Series V r ∧ LimitGraph V r g ∧ ContinuousCover V r g H ∧
  ∀ a b, V.atPair f a b → V.atPair g a b ∧ ∃ j, V.mem j V.omega ∧ Rate V r a b j

theorem realize_series (z : Generic (second A' f B') G) (w : Visible e F' G) :
    ∃ r g H, FromStems e G r ∧ RealizedSeries W' (e.j f) r g H := by
  obtain ⟨r,l⟩ := from_stems z w
  have s := series z l
  obtain ⟨g,d⟩ := limit_graph W' r
  obtain ⟨H,c⟩ := continuous_cover s d
  refine ⟨r,g,H,l,s,d,c,?_⟩
  intro a b p
  obtain ⟨v,u,q⟩ := (e.members _ _).mp p
  obtain ⟨x,x₀,rfl⟩ := B'.1 _ u
  rw [e.ordered] at q
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := W') q
  obtain ⟨j,j₀,t⟩ := old_rate z l x₀
  have i := old_real e x₀
  have k := limit_at s d i (old_real e (B'.2 _ x₀).1) j₀ t
  exact ⟨k ▸ (d.1.2 _ i).2,j,j₀,t⟩

theorem realize_factor {Z : Set V.obj} (z : Generic (tripleOrder A') Z) (d : FactorTower e A' z) :
    let b := factor_first z
    ∃ i : Inclusion (Ext b) W', (∀ t, i.j (ck b t) = e.j t) ∧
      ∃ r g H, FromStems i (secondFilter z) r ∧ RealizedSeries W' (i.j (Dyadic.F b)) r g H := by
  intro b
  obtain ⟨i,k,_,_,_,_,_,_,_,y⟩ := d
  exact ⟨i,k,realize_series (A' := refresh A' b) (B' := real_assignment b) (factor_second z) y⟩

end IU13B2.Dyadic.InternalTree.Rise
