import RelayPostPoint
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

variable {Y₂ π₂ T₂ L₂ X₂ P₂ Q₂ : E.obj} {W₂ : Stock E} {H₂ : Set E.obj}

theorem fulfilled.compatible (m : localJoint E Y₂ W₂ X₂ P₂ Q₂ T₂ L₂) (a : openShelves E Y₂ π₂)
    {v : V.obj → E.obj} (y : fulfilled V U C₀ R i I E Y₂ v)
    (g : LocalFilter E T₂ L₂ Y₂ (filtered E T₂ H₂))
    (b : activePoint V U C₀ i I E v H₂ p) (c : activePoint V U C₀ i I E v H₂ q) :
    Bank13B2.common V C₀ R p q := by
  obtain ⟨_,p₀,x,s,_,_,px,ps,u,h⟩ := b
  obtain ⟨_,q₀,z,t,_,_,qz,qt,w,k⟩ := c
  have r : Fiber V i C₀ I p s := ⟨p₀,ps,x,u,px⟩
  have l : Fiber V i C₀ I q t := ⟨q₀,qt,z,w,qz⟩
  exact y.2.1 p q s t r l (m.compatible a g ⟨h,m.valid a (y.1 _ _ r)⟩ ⟨k,m.valid a (y.1 _ _ l)⟩)

theorem Serviced.returned [Countable E.obj] (h : Serviced V U J B R) (i₀ : V.mem i J)
    (k : Cut V B i A) (j : V.mem (V.succ i) J ∨ V.succ i = J) (l : Cut V B (V.succ i) C₀)
    (w : LocalFilter V A R U I)
    (v : Visible e G₀ I) (b : forcingPair E (e.j U) Y₂ (e.j A) (e.j L') G₀)
    (m : localJoint E Y₂ W₂ X₂ P₂ Q₂ T₂ L₂) (a : openShelves E Y₂ π₂)
    (o : masterJoint E Y₂ W₂ T₂ L₂) (y : fulfilled V U C₀ R i I E Y₂ (localRead e G₀))
    (x₀ : V.mem q C₀) (z : Bank13B2.Prefix V q i r) (u : r ∈ I) :
    ∃ F, Generic (tripleOrder W₂) F ∧ LocalFilter E T₂ L₂ Y₂ (filtered E T₂ F) ∧
      let D := raisedFilter V U C₀ R i I E (localRead e G₀) F
      LocalFilter V C₀ R U D ∧ segment V D A = I ∧ q ∈ D := by
  obtain ⟨t,t₀,d⟩ := h.at_point i₀ j l m a y x₀ z u
  obtain ⟨p,b₀,f⟩ := o _ t₀
  obtain ⟨F,g,n⟩ := generate (tripleOrder W₂) b₀.1
  obtain ⟨n₀,g',_⟩ := f _ g n
  have e₀ (x) (m₀ : V.mem x U) := (b.values (localRead e G₀ x)).mpr ⟨_,(e.mem _ _).mpr m₀,rfl⟩
  have hits := h.hits_sheet j l m a v e₀ y g'
  obtain ⟨q₁,q₂⟩ := h.raised i₀ k j l w hits (fun _ b _ c => y.compatible m a g' b c)
  refine ⟨F,g,g',q₁,q₂,?_⟩
  rcases d _ n₀.1 with t|t
  · exact t
  rw [←q₂] at t
  exact t.1

end IU13B2.Dyadic.InternalTree.Loom
