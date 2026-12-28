import RelaySeamPulse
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

theorem quickRead.only (h : quickRead V B Z J) (b : Serviced V U J B R)
    (j : V.mem J V.omegaTwo) (m : V.mem a J) (n₀ : V.mem n V.omega)
    (k : Cut V B (V.succ a) Q) (g : LocalFilter V B R U G) :
    observedBits V Z G a n ↔ observedBits V Z (segment V G Q) a n := by
  refine ⟨?_,fun ⟨_,u,_,t,z⟩ => ⟨_,u.1,_,t.1,z⟩⟩
  rintro ⟨p,v,q,w,y⟩
  have v₀ := (g.inside _ v).2
  have w₀ := (g.inside _ w).2
  obtain ⟨x,d⟩ := h a m n n₀ p v₀ q w₀ y
  have e : V.mem q Q := (k _).mpr ⟨w₀,fun i l => (V.mem_succ _ _).mpr (.inl (x _ l))⟩
  obtain ⟨r,c⟩ := prefix_exists V p (V.succ a)
  have f : V.mem r B ∧ V.atPair R p r := by
    rcases next_within j m with i|i
    · obtain ⟨r₀,_,r₁,_⟩ := b.project.project i v₀ c
      exact ⟨r₀,r₁⟩
    rw [i] at c
    rw [prefix_eq c (b.project p v₀).1]
    exact ⟨v₀,b.law.refl _ v₀⟩
  exact ⟨r,⟨g.weak _ v _ (b.transitive _ b.carrier _ f.1) f.1 f.2,
    (k _).mpr ⟨f.1,prefix_early c⟩⟩,q,⟨w,e⟩,d _ f.1 c⟩

def inTime (V : ZFCModel.{0}) (Z S Q i : V.obj) (H G : Set V.obj) :=
  ∀ a, V.mem a i → ∀ n, V.mem n V.omega →
    (observedBits V Z (segment V H Q) a n ↔ observedBits V S G a n)

theorem quickRead.join (h : quickRead V B Z J) (b : Serviced V U J B R)
    (j : V.mem J V.omegaTwo) (g : LocalFilter V B R U G)
    (r : ∀ a, V.mem a J → ∃ Q, Cut V B (V.succ a) Q ∧
      ∀ n, V.mem n V.omega →
        (observedBits V Z (segment V G Q) a n ↔ observedBits V S I a n)) :
    ∀ a n, V.mem n V.omega → V.mem a J →
      (observedBits V Z G a n ↔ observedBits V S I a n) := by
  intro a n d m
  obtain ⟨_,k,w⟩ := r a m
  exact (h.only b j m d k g).trans (w _ d)

end IU13B2.Dyadic.InternalTree.Loom
