import RelayBindAll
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


theorem empty_row (k : Bank13B2.Prefix V p V.empty x) : x = V.empty := by
  apply V.laws.ext
  intro t
  refine ⟨fun e => ?_,fun e => (V.laws.empty_spec _ e).elim⟩
  obtain ⟨_,_,_,_,n⟩ := (k _).mp e
  exact (V.laws.empty_spec _ n).elim

theorem Serving.zero (h : Serving V U J B R) (it : Iteration V P L T D₀)
    (d : Cut V B V.empty A) (c : Cut V P V.empty X) (m : V.mem p B) (Z S : V.obj) :
    posted V V.omega P L U B R Z S V.empty A X V.empty (V.singleton (V.ordered V.empty V.empty))
      (V.singleton (V.ordered p V.empty)) := by
  have a := blank_at it c
  have b : V.mem V.empty A := (d _).mpr ⟨h.blank,
    by rintro _ ⟨_,i⟩; exact (V.laws.empty_spec _ i).elim⟩
  have z := h.transitive _ h.carrier _ h.blank
  have u (y) (t : V.mem y A) : y = V.empty := by
    obtain ⟨i,e⟩ := (d _).mp t
    apply V.laws.ext
    intro x
    refine ⟨fun l => ?_,fun l => (V.laws.empty_spec _ l).elim⟩
    obtain ⟨_,_,_,rfl,_⟩ := ((h.project y i).1 x).mp l
    exact (V.laws.empty_spec _ (e _ ⟨_,l⟩)).elim
  refine ⟨a,one_row h.blank a,one_row m a,?_⟩
  intro _ G _ j
  have k := one_hit V.empty j
  have r := h.law.refl _ h.blank
  have t := one_hit p j
  refine ⟨⟨⟨?_,⟨_,(k _).mpr rfl⟩,?_,?_,?_⟩,
    ⟨p,m,h.transitive _ h.carrier _ m,(t _).mpr rfl,fun _ l => (t _).mp l⟩,
    fun _ _ _ l => (k _).mpr (empty_row l)⟩,fun _ l => (V.laws.empty_spec _ l).elim⟩
  · intro x i
    rw [(k _).mp i]
    exact ⟨z,b⟩
  · exact fun _ _ _ _ v _ => (k _).mpr (u _ v)
  · intro x i y v
    rw [(k _).mp i,(k _).mp v]
    exact ⟨_,(k _).mpr rfl,r,r⟩
  intro D e w
  obtain ⟨x,l,_⟩ := w.2 _ b
  exact ⟨x,(k _).mpr (u _ (w.1 _ l)),h.transitive _ e _ l,l⟩

end IU13B2.Dyadic.InternalTree.Loom
