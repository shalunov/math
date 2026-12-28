import ShuttleCoordinates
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def primaryTrace (V : ZFCModel.{0}) (L A U f Q₀ R₀ p : V.obj) (G : Set V.obj) :=
  let F := ownFilter V A f (segment V G R₀)
  LocalFilter V (V.app f R₀) (V.app f L) U F ∧ V.app f p ∈ F ∧
  ∀ x, V.mem x A → V.mem x (C V) →
    (∀ y, rootValue V (V.app f Q₀) (V.app f R₀) F x y ↔ rootValue V Q₀ R₀ G x y) ∧
    ∃ y, V.mem y (C V) ∧ V.mem y A ∧ rootValue V Q₀ R₀ G x y

def primaryMasters (V : ZFCModel.{0}) (P L A U f Q₀ R₀ Q : V.obj) (o : OrderOn V Q L) :=
  Cut V P (V.app f V.omegaTwo) Q ∧ V.sub R₀ Q ∧
  ∀ p, V.mem p R₀ → V.mem p A → ∃ q, V.mem q Q ∧ V.atPair L q p ∧
    Reading.Master V R₀ L A q ∧
    ∀ {G}, Generic (internalOrder o) G → q ∈ G → primaryTrace V L A U f Q₀ R₀ p G

theorem primary_master [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock V)
    (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownApp ∈ forms) (d₀ : ownDense ∈ forms)
    (k : slotLaw V A f Q₀ R₀) (j : V.mem R₀ A) (i : V.mem L A)
    (closed : ∀ p, V.mem p A → V.mem p R₀ → ∀ t, rootSlot V Q₀ p t → V.mem t A)
    (d : domainMap V Q₀ R₀ w) (t : V.mem w A)
    (test : testMap V R₀ L X v) (b : V.mem v A)
    (ready : Rise.Ready V P L A) (ht : V.mem V.omegaTwo A)
    (cut : Cut V P (V.app f V.omegaTwo) Q) :
    primaryMasters V P L A U f Q₀ R₀ Q (cut_order sys.iter.orderOn cut) := by
  have z := own_ordinal c ht V.laws.omegaTwo_spec.1.1
  have e := one_sub z (own_height c ht).2.1
  have r := cut_inside s.right cut e
  refine ⟨cut,r,?_⟩
  intro p u p₀
  have one := c.hull.digits _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  obtain ⟨q,l,n⟩ := every_cut sys ready s.next one R₀ s.right p u p₀
  refine ⟨q,r _ n.1,l,n,?_⟩
  intro G g q₀
  have e₀ := earlier_generic sys.iter z cut s.right e s.next g
  have l₀ : q ∈ segment V G R₀ := ⟨q₀,n.1⟩
  exact ⟨local_down c h a d₀ j i test b _ n e₀ l₀,
    (own_iff c p₀).mpr (e₀.weaker _ l₀ _ ⟨n.1,u,l⟩),fun _ x₀ u₀ =>
      primary_agreement s m W c h a k j closed d t e₀ (local_hits _ n e₀ l₀) x₀ u₀⟩

end IU13B2.Dyadic.InternalTree.Loom
