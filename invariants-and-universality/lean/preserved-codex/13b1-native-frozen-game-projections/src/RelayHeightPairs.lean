import RelayHeightWalk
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

def twinStep (V : ZFCModel.{0}) (R : V.obj → V.obj → V.obj → V.obj → V.obj → Prop)
    (n p q : V.obj) :=
  ∃ i j x y, p = V.ordered i x ∧ q = V.ordered j y ∧ R n i x j y

theorem pairedWalk {P : V.obj → V.obj → V.obj → V.obj → V.obj → Prop}
    (a : V.Product U X H) (w : V.sub A H)
    (p : V.Product V.omega A T) (r : V.Rel T T R (indexedStep V (twinStep V P)))
    (s : ∀ n i x, V.mem n V.omega → V.mem (V.ordered i x) A →
      ∃ j y, V.mem (V.ordered j y) A ∧ P n i x j y)
    (e : V.mem (V.ordered i x) A) :
    ∃ f g, V.Map f V.omega U ∧ V.Map g V.omega X ∧ V.app f V.empty = i ∧ V.app g V.empty = x ∧
      ∀ n, V.mem n V.omega → V.mem (V.ordered (V.app f n) (V.app g n)) A ∧
        P n (V.app f n) (V.app g n) (V.app f (V.succ n)) (V.app g (V.succ n)) := by
  obtain ⟨b,m,d,l⟩ := indexedWalk p r (by
    intro n z k t
    obtain ⟨j,y,_,_,rfl⟩ := (a _).mp (w _ t)
    obtain ⟨u,v,o,c⟩ := s _ _ _ k t
    exact ⟨_,o,j,u,y,v,rfl,rfl,c⟩) e
  obtain ⟨_,k⟩ := V.relate V.omega U (V.env b)
    (fun s => ∃ z y, V.atPair (s 2) (s 0) z ∧ z = V.ordered (s 1) y) (by int16410)
  change V.Rel V.omega U _ (fun n i => ∃ z y, V.atPair b n z ∧ z = V.ordered i y) at k
  obtain ⟨_,k'⟩ := V.relate V.omega X (V.env b)
    (fun s => ∃ z y, V.atPair (s 2) (s 0) z ∧ z = V.ordered y (s 1)) (by int16410)
  change V.Rel V.omega X _ (fun n i => ∃ z y, V.atPair b n z ∧ z = V.ordered y i) at k'
  obtain ⟨f,u,t⟩ := select k (by
    intro n v
    obtain ⟨_,_,h,_,q⟩ := (a _).mp (w _ (m.2 _ v).1)
    exact ⟨_,h,_,_,(m.2 _ v).2,q⟩)
  obtain ⟨g,z,t'⟩ := select k' (by
    intro n v
    obtain ⟨_,_,_,h,q⟩ := (a _).mp (w _ (m.2 _ v).1)
    exact ⟨_,h,_,_,(m.2 _ v).2,q⟩)
  have eq (n) (v : V.mem n V.omega) : V.app b n = V.ordered (V.app f n) (V.app g n) := by
    obtain ⟨_,_,h,q⟩ := t _ v
    obtain ⟨_,_,h',q'⟩ := t' _ v
    have b₁ := (map_at m h).trans q
    have b₂ := (map_at m h').trans q'
    exact (ordered_inj (M := V) (b₁.symm.trans b₂)).2 ▸ b₁
  obtain ⟨y₀,y₁⟩ := ordered_inj (M := V) ((eq _ V.laws.infinity.1.1).symm.trans d)
  refine ⟨_,_,u,z,y₀,y₁,?_⟩
  intro n v
  refine ⟨(eq _ v) ▸ (m.2 _ v).1,?_⟩
  obtain ⟨_,_,_,_,h,h',l₀⟩ := l _ v
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ((eq _ v).symm.trans h)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ((eq _ (V.laws.infinity.1.2 _ v)).symm.trans h')
  exact l₀

end IU13B2.Dyadic.InternalTree.Loom
