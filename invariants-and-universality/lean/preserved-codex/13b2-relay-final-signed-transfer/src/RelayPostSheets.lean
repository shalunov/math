import RelayPostPrefix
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

noncomputable def localRead (e : Inclusion V E) (G₀ : E.obj) (x : V.obj) :=
  interpret E G₀ (e.j x)

def fulfilled (V : ZFCModel.{0}) (U C R i : V.obj) (I : Set V.obj)
    (E : ZFCModel.{0}) (Y : E.obj) (v : V.obj → E.obj) :=
  (∀ p y, Fiber V i C I p y → validAll E Y E.omega E.empty (v y)) ∧
  (∀ p q y z, Fiber V i C I p y → Fiber V i C I q z →
    compatibleHere E Y E.omega E.empty (v y) (v z) → Bank13B2.common V C R p q) ∧
  ∀ D, V.mem D U → DenseOn V C R D → ∃ N, V.mem N U ∧ Rise.Sheet V i C C D N ∧
    denseHere E Y E.omega E.empty (v N)

theorem Serviced.hits_sheet (h : Serviced V U J B R)
    (j : V.mem (V.succ i) J ∨ V.succ i = J) (l : Cut V B (V.succ i) C₀)
    (m : localJoint E Y₂ W₂ X₂ P₂ Q₂ T₂ L₂) (a : openShelves E Y₂ π₂)
    (v : Visible e G₀ I) (val_in : ∀ t, V.mem t U → E.mem (localRead e G₀ t) Y₂)
    (y : fulfilled V U C₀ R i I E Y₂ (localRead e G₀))
    (g : LocalFilter E T₂ L₂ Y₂ (filtered E T₂ H₂)) :
    Hits V C₀ R U {p | activePoint V U C₀ i I E (localRead e G₀) H₂ p} := by
  intro D d u
  obtain ⟨N,n,c,b⟩ := y.2.2 _ d u
  obtain ⟨_,o,_,t⟩ := g.meets _ (val_in _ n) (m.dense a b)
  · obtain ⟨z,⟨x,s,l'⟩,rfl⟩ := (visible_members v _ _).mp t
    obtain ⟨p,t₁,_,t₂,t₃,t₄⟩ := (c z x).mp l'
    have q := h.transitive _ (h.earlyIn l j) _ t₁
    obtain ⟨z₀,x₀⟩ := Fragment.components h.transitive (h.transitive _ n _ l')
    exact ⟨p,⟨q,t₁,x,z,x₀,z₀,t₄,t₃,s,o.1⟩,q,t₂⟩

end IU13B2.Dyadic.InternalTree.Loom
