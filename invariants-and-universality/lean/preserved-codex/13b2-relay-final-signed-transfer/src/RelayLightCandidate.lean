import RelayLightMatch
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

theorem beacon.watch (h : Serviced V U J B R) (i₀ : V.mem i J)
    (k₀ : Cut V B i A) (j : V.mem (V.succ i) J ∨ V.succ i = J) (l : Cut V B (V.succ i) C₀)
    (w : quickRead V B Z J)
    (m : localJoint E Y₂ W₂ X₂ P₂ Q₂ T₂ L₂) (a : openShelves E Y₂ π₂)
    (v : Visible e G₀ I)
    (y : beacon V U A C₀ R Z i k I E Y₂ e (localRead e G₀))
    (g : Generic (tripleOrder W₂) H₂) (z : LocalFilter E T₂ L₂ Y₂ (filtered E T₂ H₂))
    (r : segment V (raisedFilter V U C₀ R i I E (localRead e G₀) H₂) A = I)
    (n₀ : V.mem n V.omega) :
    observedBits V Z (raisedFilter V U C₀ R i I E (localRead e G₀) H₂) i n ↔
      ∃ x ∈ H₂, MarkStem E (e.j k) x (e.j n) := by
  constructor
  · rintro ⟨p,⟨_,p₀,t,⟨_,t₀,x,u,_,_,b,c,xi,gi⟩,f⟩,q,q₀,d⟩
    have y₀ := ((l q).mp q₀.2.1).1
    have q₁ := (k₀ _).mpr ⟨y₀,(w _ i₀ _ n₀ _ ((l _).mp p₀).1 _ y₀ d).1⟩
    refine ⟨_,gi,(y.2 t u ⟨t₀,c,x,xi,b⟩ n n₀).mpr ⟨p,p₀,f,q,?_,q₁,d⟩⟩
    rw [←r]
    exact ⟨q₀,q₁⟩
  rw [m.mark g z]
  rintro ⟨t,f,d⟩
  obtain ⟨p,u,b,rfl⟩ := y.covers m a v _ f.2
  obtain ⟨q,q₀,e₀,x,z₀,_,g₀⟩ := (y.2 _ _ b n n₀).mp d
  obtain ⟨p₀,t₁,s,z₁,b₁⟩ := b
  have t₂ := h.transitive _ (h.earlyIn l j)
  have s₀ := h.transitive _ h.carrier _ (h.project.project i₀ ((l _).mp p₀).1 b₁).1
  have u₀ := (Fragment.components h.transitive (h.transitive _ (t₂ _ p₀) _ t₁)).2
  rw [← r] at z₀
  exact ⟨q,⟨t₂ _ q₀,q₀,p,⟨t₂ _ p₀,p₀,s,u,s₀,u₀,b₁,t₁,z₁,f.1⟩,e₀⟩,x,z₀.1,g₀⟩

end IU13B2.Dyadic.InternalTree.Loom
