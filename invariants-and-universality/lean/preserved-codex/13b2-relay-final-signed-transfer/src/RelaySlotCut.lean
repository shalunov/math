import RelaySlotCondition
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

structure MatchedEnds (V : ZFCModel.{0}) (a f i j : V.obj) : Prop extends Offset V a f where
  small : V.sub i V.omegaTwo
  long : V.sub j V.omegaTwo
  first : V.sub a j
  exactSlots : ∀ x, V.mem x V.omegaTwo → (V.mem (V.app f x) j ↔ V.mem x i)

theorem Offset.matched (d : Offset V a f) (h : V.mem i V.omegaTwo) :
    MatchedEnds V a f i (V.app f i) := by
  have op := V.laws.omegaTwo_spec.1.1.1
  refine ⟨d,op _ h,op _ (d.map.2 _ h).1,fun z w => (d.row _ h z).mpr (.inl w),?_⟩
  intro x b
  refine ⟨fun u => ?_,d.strict h⟩
  obtain ⟨q,v,z⟩ := ((d.row _ h _).mp u).resolve_left (d.after b)
  exact (d.unique _ _ (op _ h _ v) b z) ▸ v

theorem Offset.last (d : Offset V a f) :
    MatchedEnds V a f V.omegaTwo V.omegaTwo :=
  ⟨d,fun _ => id,fun _ => id,V.laws.omegaTwo_spec.1.1.1 _ d.start,
    fun x m => ⟨fun _ => m,fun _ => (d.map.2 x m).1⟩⟩

theorem MatchedEnds.above (d : MatchedEnds V a f i j) (e : Inclusion V E)
    (h : e.j V.omegaTwo = E.omegaTwo) :
    MatchedEnds E (e.j a) (e.j f) (e.j i) (e.j j) := by
  have sub {x y} (u : V.sub x y) : E.sub (e.j x) (e.j y) := by
    intro z l
    obtain ⟨_,m,rfl⟩ := (e.members _ _).mp l
    exact (e.mem _ _).mpr (u _ m)
  refine ⟨d.toOffset.absolute e h,h ▸ sub d.small,h ▸ sub d.long,sub d.first,?_⟩
  intro z l
  rw [← h] at l
  obtain ⟨x,m,rfl⟩ := (e.members _ _).mp l
  rw [map_at (lift_map e d.map) ((e.graph _ _ _).mpr (d.map.2 _ m).2),e.mem,e.mem]
  exact d.exactSlots _ m

theorem MatchedEnds.supports (d : MatchedEnds V a f i j) (s : V.sub S i) (u : Count V S) :
    ∃ B, V.sub B j ∧ Count V B ∧
      (∀ y, V.mem y B → ¬ V.mem y a) ∧
      ∀ x, V.mem x V.omegaTwo → (V.mem (V.app f x) B ↔ V.mem x S) := by
  have l : V.sub S V.omegaTwo := fun _ h => d.small _ (s _ h)
  obtain ⟨g,m,z⟩ := mapped_subset d.map l
  obtain ⟨B,k⟩ := image_graph m
  obtain ⟨_,b,o⟩ := k u
  refine ⟨B,?_,b,?_,?_⟩
  · intro y h
    obtain ⟨x,q,rfl⟩ := (o _).mp h
    rw [z _ q]
    exact (d.exactSlots x (l x q)).mpr (s _ q)
  · intro y h
    obtain ⟨x,q,rfl⟩ := (o _).mp h
    rw [z _ q]
    exact d.toOffset.after (l _ q)
  intro x h
  refine ⟨fun w => ?_,fun q => (o _).mpr ⟨_,q,z _ q⟩⟩
  obtain ⟨y,r,v⟩ := (o _).mp w
  rw [z _ r] at v
  exact (d.toOffset.unique _ _ (l _ r) h v) ▸ r

end IU13B2.Dyadic.InternalTree.Loom
