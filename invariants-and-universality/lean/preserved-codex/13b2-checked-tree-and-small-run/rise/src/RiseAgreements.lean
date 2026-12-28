import RiseSameStage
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

def UnboundedMatch (V : ZFCModel.{0}) (x y f : V.obj) :=
  ∀ a, V.mem a V.omegaOne → ∃ n, V.mem n V.omegaOne ∧ V.mem a n ∧
    V.atPair f (V.app x n) (V.app y n)

theorem agree_in_final (g : Generic (first V) G) (e : Inclusion V W') (j : Inclusion (Ext g) W')
    (k : ∀ t, j.j (ck g t) = e.j t) (one : e.j V.omegaOne = W'.omegaOne)
    (m : V.Map x V.omegaOne (C V)) (f : W'.InjOn (e.j x) W'.omegaOne)
    (n : V.Map y V.omegaOne (C V)) :
    W'.Map (j.j (Dyadic.F g)) (e.j (C V)) (e.j (C V)) ∧
      UnboundedMatch W' (e.j x) (e.j y) (j.j (Dyadic.F g)) := by
  have z := lift_map j (f_total g)
  have s : j.j (ck g (C V)) = e.j (C V) := k _
  rw [s] at z
  rw [←one] at f
  have app (f i) (d : V.Map f V.omegaOne (C V)) (a : V.mem i V.omegaOne) :
      W'.app (e.j f) (e.j i) = e.j (V.app f i) :=
    map_at (lift_map e d) ((e.graph _ _ _).mpr (d.2 _ a).2)
  have v : V.InjOn x V.omegaOne := by
    intro p q a b w
    apply e.inj
    apply f _ _ ((e.mem _ _).mpr a) ((e.mem _ _).mpr b)
    rw [app _ _ m a,app _ _ m b,w]
  refine ⟨z,?_⟩
  intro a t
  rw [←one] at t
  obtain ⟨i,u,rfl⟩ := (e.members _ _).mp t
  obtain ⟨b,h,l,p⟩ := generic_match g m v n u
  refine ⟨_,one ▸ (e.mem _ _).mpr h,(e.mem _ _).mpr l,?_⟩
  rw [app _ _ m h,app _ _ n h,←k,←k]
  apply (j.graph _ _ _).mpr
  rw [←p]
  exact ((f_total g).2 _ (((emb g).mem _ _).mpr (m.2 _ h).1)).2

end IU13B2.Dyadic.InternalTree.Rise
