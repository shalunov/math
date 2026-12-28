import RelayInternalAddresses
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

structure PackedMap (V : ZFCModel.{0}) (A f g X Y : V.obj) : Prop where
  map : V.Map (V.app f g) (V.app f X) (V.app f Y)
  eval : ∀ x, V.mem x A → V.mem x X → V.app (V.app f g) (V.app f x) = V.app f (V.app g x)
  onto : V.Onto (V.app f g) (V.app f X) (V.app f Y)

theorem pack_map (c : Collapse V H A U f l) (d : bothWays V A) (a : V.mem g A)
    (b : V.mem X A) (e : V.mem Y A) (m : V.Map g X Y) (o : V.Onto g X Y) :
    PackedMap V A f g X Y := by
  have pairs (z) (j : V.mem z (V.app f g)) :
      ∃ x, V.mem x A ∧ V.mem x X ∧ z = V.ordered (V.app f x) (V.app f (V.app g x)) := by
    obtain ⟨_,v,t,rfl⟩ := (c.graph.image a).mp j
    obtain ⟨x,i,rfl⟩ := m.1 _ t
    exact ⟨x,(c.unpack v).1,i,c.ordered v⟩
  have entry (x) (i : V.mem x A) (j : V.mem x X) :=
    (c.graph_entry a i (d.app m a i j)).mpr (m.2 _ j).2
  have val (x) (i : V.mem x A) (j : V.mem x X) :
      V.app (V.app f g) (V.app f x) = V.app f (V.app g x) := by
    apply V.laws.application _ _ _ (entry _ i j)
    intro y u
    obtain ⟨z,v,_,k⟩ := pairs _ u
    obtain ⟨r,s⟩ := ordered_inj (M := V) k
    have r₀ := c.injective _ _ i v r
    subst z
    exact s
  refine ⟨⟨?_,?_⟩,val,?_⟩
  · intro z j
    obtain ⟨x,v,i,rfl⟩ := pairs _ j
    exact ⟨_,(c.reflects v b).mpr i,by rw [val _ v i]⟩
  · intro z j
    obtain ⟨x,v,i,rfl⟩ := (c.graph.image b).mp j
    rw [val _ v i]
    exact ⟨(c.reflects (d.app m a v i) e).mpr (m.2 _ i).1,entry _ v i⟩
  intro z j
  obtain ⟨y,v,i,rfl⟩ := (c.graph.image e).mp j
  obtain ⟨_,n,rfl⟩ := o y i
  obtain ⟨x,r,t⟩ := d.2 _ _ a v ⟨_,(m.2 _ n).2⟩
  exact ⟨_,(c.reflects r b).mpr (pair_domain m t).1,by
    rw [val _ r (pair_domain m t).1,map_at m t]⟩

end IU13B2.Dyadic.InternalTree.Loom
