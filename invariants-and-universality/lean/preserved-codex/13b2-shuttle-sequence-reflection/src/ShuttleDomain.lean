import ShuttleFiltered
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

def listed (V : ZFCModel.{0}) (Q₀ p x y : V.obj) :=
  ∃ b a, rootSlot V Q₀ p (V.ordered b a) ∧ V.atPair b x y

theorem value_iff (V : ZFCModel.{0}) (Q₀ R₀ : V.obj) (G : Set V.obj) (x y : V.obj) :
    rootValue V Q₀ R₀ G x y ↔ ∃ p ∈ segment V G R₀, listed V Q₀ p x y := by
  constructor
  · rintro ⟨p,l,v,w,b,a,t,j⟩
    exact ⟨p,l,b,a,⟨v,w,t⟩,j⟩
  rintro ⟨p,l,b,a,⟨v,w,t⟩,j⟩
  exact ⟨p,l,v,w,b,a,t,j⟩

theorem listed_extends [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock V) (i : V.mem p R₀)
    (j : V.mem q R₀) (d : V.atPair L p q) (k : listed V Q₀ q x y) :
    listed V Q₀ p x y := by
  obtain ⟨b,a,t,u⟩ := k
  obtain ⟨v,l⟩ := root_order s i j d t
  have e := ((root_table s m W).2.2 _ _ _ _ i j l t).mp d
  obtain ⟨b₀,a₀,h₀,_,_,_,rfl⟩ := split_triple W e.1
  obtain ⟨b₁,a₁,h₁,_,_,_,w⟩ := split_triple W e.2.1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
  exact ⟨_,_,l,((step_iff _ _ _ _ _ _ _).mp e.2.2).1 _ u⟩

def domainMap (V : ZFCModel.{0}) (Q₀ R₀ w : V.obj) :=
  V.Map w (C V) (V.power R₀) ∧ ∀ x, V.mem x (C V) → ∀ p,
    V.mem p (V.app w x) ↔ V.mem p R₀ ∧ ∃ y, listed V Q₀ p x y

theorem domain_dense [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock V)
    (h : domainMap V Q₀ R₀ w) (i : V.mem x (C V)) :
    DenseOn V R₀ L (V.app w x) := by
  refine ⟨fun _ a => ((h.2 _ i _).mp a).1,?_⟩
  intro p b
  obtain ⟨G,g,t⟩ := generate (internalOrder s.it.orderOn) ((s.right _).mp b).1
  obtain ⟨y,_,r,_⟩ := root_total s m g i
  obtain ⟨q,a,l⟩ := (value_iff _ _ _ _ _ _).mp r
  obtain ⟨z,k,d,e⟩ := (segment_generic s.it s.next s.right g).directed _ ⟨t,b⟩ _ a
  exact ⟨z,(h.2 _ i _).mpr ⟨k.2,y,listed_extends s m W k.2 a.2 e.2.2 l⟩,d.2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
