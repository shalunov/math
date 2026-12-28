import RelayChartRow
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

def splitChart (V : ZFCModel.{0}) (π f g : V.obj) :=
  BorelMap V f ∧ BorelMap V g ∧
  ∀ x y t, V.mem x (C V) → V.mem y (C V) → V.mem t (C V) →
    JoinBits V π x y t → V.app f t = x ∧ V.app g t = y

theorem splitChart.obtain_maps (d₁ : Grid V π) : ∃ f g, splitChart V π f g := by
  obtain ⟨f,b,l⟩ := chart_row d₁ V.laws.infinity.1.1
  obtain ⟨g,c,r⟩ := chart_row d₁ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  refine ⟨_,_,b,c,?_⟩
  intro x y t u v w h
  have same {x y} (a : V.mem x (C V)) (b : V.mem y (C V))
      (i : ∀ n, V.mem n V.omega → (V.mem n x ↔ V.mem n y)) : x = y :=
    V.laws.ext _ _ (fun n => ⟨fun m => (i _ ((V.laws.power_spec _ _).mp a _ m)).mp m,
      fun m => (i _ ((V.laws.power_spec _ _).mp b _ m)).mpr m⟩)
  exact ⟨same (b.1.2 _ w).1 u (fun n i => (l _ w n).trans (left_row d₁ h i)),
    same (c.1.2 _ w).1 v (fun n i => (r _ w n).trans (right_row d₁ h i))⟩

def ontoChart (V : ZFCModel.{0}) {n : Nat} (K : Fin n → V.obj) :=
  (∀ i, BorelMap V (K i)) ∧ ∀ v, realBlock V v → ∃ t, V.mem t (C V) ∧
    (fun i => V.app (K i) t) = v

theorem ontoChart.exists_maps (d₁ : Grid V π) (n : Nat) :
    ∃ K : Fin n → V.obj, ontoChart V K := by
  obtain ⟨f,g,a,b,c⟩ := splitChart.obtain_maps d₁
  induction n with
  | zero =>
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,fun v _ => ⟨_,digit_is_real V.laws.infinity.1.1,?_⟩⟩
    exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨K,p,q⟩ := ih
    choose J j k using fun i => compose b (p i)
    refine ⟨Fin.cons f J,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact a
      | succ i => simpa only [Fin.cons_succ] using j i
    intro v m
    obtain ⟨y,u,e⟩ := q (fun i => v i.succ) (fun i => m i.succ)
    obtain ⟨t,w,h⟩ := join_bits d₁ (v 0) y
    obtain ⟨l,r⟩ := c _ _ _ (m 0) u w h
    refine ⟨t,w,funext ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact l
    | succ i =>
      rw [Fin.cons_succ,k i _ w,r]
      exact congrFun e i

end IU13B2.Dyadic.InternalTree.Loom
