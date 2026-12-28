import RelayFallenHits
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

theorem forcingPair.record (a : forcingPair V U Y P L B) :
    ∃ g, recordedValues V U B Y g := by
  obtain ⟨R,g,e⟩ := Read.evaluate a.ground B
  have x (i) (m : V.mem i U) : V.app g i = interpret V B i :=
    (interprets _ _ _).choose_spec _ _ _ e m
  have map : V.Map g U Y := ⟨e.map.1,fun i m =>
    ⟨(a.values _).mpr ⟨_,m,(x i m).symm⟩,(e.map.2 _ m).2⟩⟩
  refine ⟨g,a.extension,a.sub,a.filter,(readRule_iff a.ground).mpr ⟨a.ground,map,e.rule⟩,?_⟩
  intro y n
  obtain ⟨i,m,rfl⟩ := (a.values _).mp n
  exact ⟨i,m,by rw [←x _ m]; exact (map.2 _ m).2⟩

theorem recordedValues.recover (a : recordedValues V U B Y g)
    (t : V.isTrans U) (p : V.mem P U) (l : V.mem L U)
    (h : OrderOn V P L) (v : LocalFilter V P L U (SetOf V B)) :
    forcingPair V U Y P L B ∧ V.AtMost Y U := by
  obtain ⟨tr,sub,b,r,o⟩ := a
  have e := (readRule_iff t).mp r
  have f (i) (m : V.mem i U) : V.app g i = interpret V B i :=
    (interprets _ _ _).choose_spec _ _ _ e m
  have z : V.Onto g U Y := by
    intro y n
    obtain ⟨i,u,j⟩ := o _ n
    exact ⟨i,u,map_at e.map j⟩
  refine ⟨⟨t,tr,sub,p,l,b,h,v,fun y => ?_⟩,size_of_range e.map z⟩
  constructor
  · intro n
    obtain ⟨i,m,rfl⟩ := z _ n
    exact ⟨i,m,(f _ m).symm⟩
  rintro ⟨i,m,rfl⟩
  rw [←f _ m]
  exact (e.map.2 _ m).1

end IU13B2.Dyadic.InternalTree.Loom
