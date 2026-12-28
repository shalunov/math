import WeftRootSupply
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

theorem root_change [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (c : Cut V P J Q) (i : V.mem J V.omegaOne)
    (n : V.mem V.empty J) (h : V.mem p Q) :
    ∃ B, Count V B ∧
      ∀ x y, V.mem x (C V) → ¬ V.mem x B → V.mem y (C V) →
      ∃ q, Refines (internalOrder (cut_order s.it.orderOn c)) q p ∧
        ∀ {G : Set V.obj}, Generic (internalOrder (cut_order s.it.orderOn c)) G →
          q ∈ G → rootValue V Q₀ R₀ G x y := by
  have o := ord_mem V.laws.omegaOne_spec.1.1 i
  obtain ⟨G,g,b⟩ := generate (internalOrder s.it.orderOn) ((c _).mp h).1
  obtain ⟨u,d⟩ := prefix_exists V p (V.succ V.empty)
  have z := at_prefix s.it ((meeting_iff _).mp g) s.next s.right b d
  obtain ⟨B,r,l⟩ := free_prefix s m g z
  refine ⟨B,r,?_⟩
  intro x y k t f
  obtain ⟨a,v,a₀,w,j,e⟩ := l x y k t f
  have a₁ := cut_inside s.right c (one_sub o n) _ a₀
  obtain ⟨q,k₀,y₀,w₀⟩ := ((cut_projection s.it o c).restrict _ s.next _ _ h d).2.2.2
    _ a₁ ((s.right _).mp a₀).2 w
  refine ⟨q,⟨k₀,h,y₀⟩,?_⟩
  intro H g₀ i₀
  exact ⟨a,⟨g₀.weaker _ i₀ _ ⟨k₀,a₁,w₀⟩,a₀⟩,v,j,e⟩

theorem root_possible [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (c : Cut V P J Q) (i : V.mem J V.omegaOne)
    (n : V.mem V.empty J) (h : V.mem p Q) :
    ∃ B, Count V B ∧
      ∀ x y, V.mem x (C V) → ¬ V.mem x B → V.mem y (C V) →
      ∃ G, Generic (internalOrder (cut_order s.it.orderOn c)) G ∧ p ∈ G ∧ rootValue V Q₀ R₀ G x y := by
  obtain ⟨B,b,t⟩ := root_change s m c i n h
  refine ⟨B,b,?_⟩
  intro x y a k j
  obtain ⟨q,l,r⟩ := t x y a k j
  obtain ⟨G,g,z⟩ := generate _ l.1
  exact ⟨G,g,g.weaker _ z _ l,r g z⟩

end IU13B2.Dyadic.InternalTree.Loom
