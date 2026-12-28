import RelayBindItinerary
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


theorem gate.condition (s : gate V Ω P L U B R Z S δ i b N F) :
    V.mem b P ∧ early V b i := by
  obtain ⟨_,_,_,_,c,k⟩ := s
  exact (c _).mp k.1

theorem gate.same (s : gate V Ω P L U B R Z S δ i b N F) (it : Iteration V P L T D₀)
    (h : OrderOn V B R) : gateStep V P L B R i b N F i b N F := by
  have v := s.condition
  obtain ⟨_,A,X,a,c,p⟩ := s
  refine ⟨refl _,earlier_prefix it v.1 v.2,⟨A,a,fun _ _ _ _ _ _ => Iff.rfl⟩,?_⟩
  intro o G g k q r
  obtain ⟨p,m,_,_,e⟩ := (p.2.2.2 o G g k).1.2.1
  rw [e _ r]
  refine ⟨m,?_⟩
  intro t f
  rw [e _ f]
  exact h.refl _ m

theorem gateStep.compose (it : Iteration V P L T D₀) (h : OrderOn V B R)
    (j₀ : V.mem j V.omegaTwo)
    (s : gate V Ω P L U B R Z S δ i b N F)
    (u : gate V Ω P L U B R Z S δ j q K H)
    (v : gate V Ω P L U B R Z S δ k r X Y)
    (a : gateStep V P L B R i b N F j q K H) (c : gateStep V P L B R j q K H k r X Y) :
    gateStep V P L B R i b N F k r X Y := by
  have m := u.condition
  have n := v.condition
  obtain ⟨_,_,_,_,_,w⟩ := u
  obtain ⟨l,d,⟨A,e,f⟩,x⟩ := a
  obtain ⟨l',d',⟨C,e',f'⟩,x'⟩ := c
  have b' : ∀ o : OrderOn V P L, ∀ G, Generic (internalOrder o) G → r ∈ G → q ∈ G :=
    fun _ _ g z => g.weaker _ z _ ⟨n.1,m.1,(it.projections.restrict _ j₀ _ _ n.1 d').2.1⟩
  refine ⟨fun _ t => l' _ (l _ t),prefix_trans l d' d,⟨A,e,?_⟩,?_⟩
  · intro o G g z p p₀
    exact (f' o G g z _ (cut_inside e e' l _ p₀)).trans (f o G g (b' o G g z) _ p₀)
  intro o G g z p p₀
  have q₀ := b' o G g z
  obtain ⟨t,t₀,_,t₁,_⟩ := (w.2.2.2 o G g q₀).1.2.1
  obtain ⟨p₁,p₂⟩ := x' o G g z p p₀
  obtain ⟨_,_,_,_,_,a₀⟩ := s
  refine ⟨p₁,?_⟩
  intro y y₀
  have h₀ := x o G g q₀ t t₁
  have y₁ : V.mem y B := by
    obtain ⟨_,_,d₀⟩ := y₀
    exact (a₀.2.2.1.pair d₀).1
  exact h.transitive _ _ _ p₁ t₀ y₁ (p₂ _ t₁) (h₀.2 _ y₀)

end IU13B2.Dyadic.InternalTree.Loom
