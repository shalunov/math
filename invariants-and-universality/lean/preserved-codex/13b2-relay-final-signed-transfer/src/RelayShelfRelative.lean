import RelayShelfRise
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

def completeInside (V : ZFCModel.{0}) (Y H : V.obj) :=
  ∀ a, V.mem a H → ∀ b, V.mem b Y → V.sub b a → V.mem b H

def innerClosed (l : List Formula) : Formula :=
  ex (both (.mem 3 0) (both (.mem 1 0) (both
    (.all (.imp (.mem 0 1) (subset 0 1)))
    (both (.all (.imp (.mem 0 1) (.all (.imp (subset 0 1) (.mem 0 2)))))
      (scopeBy 0 (push 1 (fun _ => 2)) (combineLaws l))))))

def closedLaw (l : List Formula) : Formula :=
  .all (.all (.all (.imp omegaCode (innerClosed l))))

theorem closedLaw.inside (t : V.isTrans U) (w : V.mem V.omega U)
    (h : Sat V U r₀ (closedLaw l)) (k : V.mem x U) :
    ∃ H, V.mem x H ∧ InnerModel V U H l ∧ completeInside V U H := by
  let s := push V.omega (push V.empty (push x r₀))
  have n := t _ w _ V.laws.infinity.1.1
  obtain ⟨H,m,b⟩ := (inside_ex _ _ _ _).mp
    (h x k V.empty n V.omega w (omegaCode.inside t w _))
  simp only [inside_both] at b
  obtain ⟨i,ω,c,p,q⟩ := b
  have d : completeInside V U H := fun a u y e v => p _ (t _ m _ u) u y e (fun _ _ => v _)
  refine ⟨H,i,⟨m,?_,ω,?_,?_⟩,d⟩
  · intro a v y z
    have r := t _ m _ v
    exact c _ r v y (t _ r _ z) z
  · exact fun a v y => d _ ω a v ((V.laws.power_spec _ _).mp y)
  apply (combineLaws.iff V H (basePoint V) l).mp
  apply (scope_by (combineLaws l) 0 (push 1 (fun _ => 2)) (push H s) (basePoint V)
    (t _ m) ?_).mp q
  rintro (_|i) <;> rfl

noncomputable def closedLaws (l : List Formula) :=
  closedLaw (strongLaws l) :: basicLaws l

theorem closedLaws.true_in (l : List Formula) : acceptedLaws (closedLaws l) := by
  intro V s θ i
  rcases List.mem_cons.mp i with rfl|k
  · intro x b o g
    obtain ⟨rfl,rfl⟩ := omegaCode.full V (push o (push b (push x s))) g
    obtain ⟨H,r,h⟩ := high_enough V x
    apply (holds_ex V.toSets _ _).mpr
    refine ⟨H,?_⟩
    simp only [holds_both V.toSets]
    refine ⟨r,h.omega,fun _ p _ => h.algebra.trans _ p _,fun _ p _ => h.subsets _ p _,?_⟩
    apply (scope_true V _ _ _ _ (basePoint V) ?_).mpr
    · apply (combineLaws.iff V H _ _).mpr
      intro φ m
      exact (List.mem_append.mp m).elim (h.strong _) (h.laws l _)
    rintro (_|i) <;> rfl
  exact basicLaws.true_in l _ _ _ k

end IU13B2.Dyadic.InternalTree.Loom
