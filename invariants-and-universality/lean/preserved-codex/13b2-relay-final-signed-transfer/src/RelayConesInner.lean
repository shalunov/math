import RelayConesLocalize
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU11121.Hull

structure InnerModel (V : ZFCModel.{0}) (U H : V.obj) (l : List Formula) : Prop where
  inside : V.mem H U
  transitive : V.isTrans H
  omega : V.mem V.omega H
  reals : ∀ x, V.mem x U → V.mem x (C V) → V.mem x H
  axioms : ∀ θ ∈ l, Sat V H (basePoint V) θ

theorem localLaw.inside (t : V.isTrans U) (w : V.mem V.omega U)
    (h : Sat V U r₀ (localLaw l)) (k : V.mem x U) :
    ∃ H, V.mem x H ∧ InnerModel V U H l := by
  let s := push V.omega (push V.empty (push x r₀))
  have n := t _ w _ V.laws.infinity.1.1
  obtain ⟨H,m,b⟩ := (inside_ex _ _ _ _).mp
    (h x k V.empty n V.omega w (omegaCode.inside t w _))
  simp only [inside_both] at b
  obtain ⟨i,ω,c,p,q⟩ := b
  refine ⟨H,i,m,?_,ω,?_,?_⟩
  · intro a v y z
    have r := t _ m _ v
    exact c _ r v y (t _ r _ z) z
  · intro a v y
    exact p _ v (fun _ _ => (V.laws.power_spec _ _).mp y _)
  apply (combineLaws.iff V H (basePoint V) l).mp
  apply (scope_by (combineLaws l) 0 (push 1 (fun _ => 2)) (push H s) (basePoint V)
    (t _ m) ?_).mp q
  rintro (_|i) <;> rfl

theorem InnerModel.law (h : InnerModel V U H l)
    {J : (V : ZFCModel.{0}) → V.obj → V.obj → V.obj → Prop}
    (a : portableLaw J) (i : codeOf a ∈ l) : J V H V.omega V.empty := by
  have w : ∀ n, V.mem (basePoint V n) H := by
    rintro (_|_)
    · exact h.omega
    exact h.transitive _ h.omega _ V.laws.infinity.1.1
  exact (Classical.choose_spec a V H h.transitive _ w).mp (h.axioms _ i)

end IU13B2.Dyadic.InternalTree.Loom
