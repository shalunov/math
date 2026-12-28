import RelayInnerSlots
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

theorem trigger_offer (c : Collapse V H A U f forms)
    (d : V.Rel U U S (oldSlot V A f R L a p))
    {y : E.obj} (h : genuineTrigger E E.omega E.empty (e.j A) (e.j U) (e.j R)
      (e.j L) (e.j a) (e.j f) G₀ (e.j p) y) :
    namesOffered E (e.j U) (e.j S) G₀ y := by
  obtain ⟨C',_,_,w,_,k,_,_,_,r,t,_,_,b,l,i⟩ := h
  have eq : C' = C E := E.laws.ext _ _ fun _ => (w _).trans (E.laws.power_spec _ _).symm
  subst C'
  have m := ((k _ _).mp i).2.2
  have v := (ge_iff (trans_image e c.transitive)).mp r
  obtain ⟨_,j,u,_,_,_,_,x,z,pr,o,m₀,m₁,m₂,m₃⟩ := (t _ _).mp b
  obtain ⟨q,k₀,rfl⟩ := (e.members _ _).mp j
  obtain ⟨x',x₀,rfl⟩ := (e.members _ _).mp x
  obtain ⟨i',i₀,rfl⟩ := (e.members _ _).mp z
  have n := lift_map e c.maps.1
  have edge (x) (h : V.mem x A) := (e.graph _ _ _).mpr (c.maps.1.2 _ h).2
  obtain rfl := (map_at n (edge _ x₀)).symm.trans (map_at n m₀)
  obtain rfl := (map_at n (edge _ i₀)).symm.trans (map_at n m₂)
  obtain ⟨x₁,x₂⟩ := c.maps.1.2 _ x₀
  obtain ⟨i₁,i₂⟩ := c.maps.1.2 _ i₀
  have i₃ := (e.mem _ _).mpr i₁
  have off := (e.graph _ _ _).mpr ((d.2 _ _ x₁ i₁).mpr ⟨_,_,_,k₀,(e.mem _ _).mp u,
    (e.graph _ _ _).mp l,x₀,i₀,(active_prefix_image e).mp pr,(e.graph _ _ _).mp o,x₂,i₂⟩)
  refine ⟨_,(e.mem _ _).mpr x₁,m₁,_,i₃,off,?_⟩
  rw [show interpret E G₀ (e.j (V.app f i')) = _ from
    ((interprets _ _ _).choose_spec _ _ _ v i₃).symm.trans (map_at v.map m₃)]
  exact m

theorem offered_witness (c : Collapse V H A U f forms)
    (d : V.Rel U U S (oldSlot V A f R L a p))
    (m : Visible e G₀ (ownFilter V A f G))
    {y : E.obj} (h : namesOffered E (e.j U) (e.j S) G₀ y) :
    ∃ q x i, V.mem q A ∧ V.mem q R ∧ V.atPair L q p ∧ V.mem x A ∧ V.mem i A ∧
      Bank13B2.Prefix V q a x ∧ V.atPair q a i ∧ x ∈ G ∧
      StepBelow E E.omega (C E) y (localValue e G₀ f i) := by
  obtain ⟨_,j,b,_,n,z,t⟩ := h
  obtain ⟨u,u₀,rfl⟩ := (e.members _ _).mp j
  obtain ⟨v,v₀,rfl⟩ := (e.members _ _).mp n
  obtain ⟨q,x,i,w,s,k,r,l,pr,o,a',b'⟩ := (d.2 _ _ u₀ v₀).mp ((e.graph _ _ _).mp z)
  obtain rfl := map_at c.maps.1 a'
  obtain rfl := map_at c.maps.1 b'
  exact ⟨q,x,i,w,s,k,r,l,pr,o,(own_iff c r).mp ((visible_read e m _).mp b),t⟩

end IU13B2.Dyadic.InternalTree.Loom
