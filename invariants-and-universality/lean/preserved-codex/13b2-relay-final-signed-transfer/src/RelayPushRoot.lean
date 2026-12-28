import RelayOneWitness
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

def rootPush (V : ZFCModel.{0}) (Q₀ R₀ : V.obj) (G : Set V.obj) : Set V.obj :=
  { x | ∃ p ∈ segment V G R₀, rootSlot V Q₀ p x }

theorem empty_slot (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (i : V.mem q R₀) (j : V.mem p R₀) (h : ¬∃ x, rootSlot V Q₀ q x) :
    V.atPair L p q := by
  apply (s.it.order _ _ ((s.right _).mp j).1 ((s.right _).mp i).1).mpr
  intro a t b
  obtain rfl := root_single s i b
  exact (h ⟨_,t,b,rfl⟩).elim

theorem root_push_nonempty [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀)
    (g : Generic (internalOrder (cut_order s.it.orderOn s.right)) (segment V G R₀)) :
    (rootPush V Q₀ R₀ G).Nonempty := by
  obtain ⟨H,h,e⟩ := extend_cut s.it s.next s.right g
  have j : V.mem V.empty (C V) :=
    (V.laws.power_spec _ _).mpr fun _ x => (V.laws.empty_spec _ x).elim
  obtain ⟨_,_,⟨p,l,v,u,_⟩,_⟩ := root_total s m h j
  exact ⟨_,p,e ▸ l,v,u,rfl⟩

theorem root_push_eq [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock V)
    (g : Generic (internalOrder (cut_order s.it.orderOn s.right)) (segment V G R₀)) :
    segment V G R₀ = rootPull V Q₀ R₀ (rootPush V Q₀ R₀ G) := by
  ext p
  constructor
  · exact fun h => ⟨h.2,fun _ r => ⟨_,h,r⟩⟩
  intro h
  by_cases a : ∃ x, rootSlot V Q₀ p x
  · obtain ⟨x,b⟩ := a
    obtain ⟨q,i,u⟩ := h.2 _ b
    obtain ⟨_,v,c⟩ := root_table s m W
    exact g.weaker _ i _ ⟨i.2,h.1,(c _ _ _ _ i.2 h.1 u b).mpr (IU11121.Forcing.self (v _ _ i.2 u))⟩
  obtain ⟨q,i⟩ := g.nonempty
  exact g.weaker _ i _ ⟨i.2,h.1,empty_slot s h.1 i.2 a⟩

end IU13B2.Dyadic.InternalTree.Loom
