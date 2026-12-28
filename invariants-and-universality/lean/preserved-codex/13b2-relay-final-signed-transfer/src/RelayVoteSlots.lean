import RelayVoteLanguage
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

theorem entry_collapsed (c : Collapse V H A U f forms) (e : Inclusion V E)
    (a : V.mem x A) (b : V.mem y A) (k : V.mem K A) :
    E.atPair (collapsed e f K) (collapsed e f x) (collapsed e f y) ↔ V.atPair K x y := by
  have j := c.hull.pairs _ _ a b
  change E.mem (E.ordered (e.j (V.app f x)) (e.j (V.app f y))) (e.j (V.app f K)) ↔ V.mem (V.ordered x y) K
  rw [←e.ordered,←c.ordered j,e.mem,c.reflects j k]

theorem entry_lift (e : Inclusion V E) (K x y : V.obj) :
    E.atPair (e.j K) (e.j x) (e.j y) ↔ V.atPair K x y := by
  change E.mem (E.ordered (e.j x) (e.j y)) _ ↔ V.mem (V.ordered x y) _
  rw [←e.ordered,e.mem]

theorem slot_image (c : Collapse V H A U f forms) (e : Inclusion V E)
    (l : V.mem X A) (s : V.sub X A) (y : E.obj) :
    E.mem y (collapsed e f X) ↔ ∃ x, V.mem x X ∧ collapsed e f x = y := by
  unfold collapsed
  rw [e.members]
  constructor
  · rintro ⟨_,u,rfl⟩
    obtain ⟨_,_,i,rfl⟩ := (c.graph.image l).mp u
    exact ⟨_,i,rfl⟩
  rintro ⟨_,i,rfl⟩
  exact ⟨_,(c.reflects (s _ i) l).mpr i,rfl⟩

theorem slots_pull (c : Collapse V H A U f forms) (e : Inclusion V E)
    (s : V.sub X A) (F : E.obj) :
    ∃ B, ∀ x, V.mem x X → (E.mem (e.j x) B ↔ E.mem (collapsed e f x) F) := by
  obtain ⟨B,b⟩ := E.cut (e.j X) (push (e.j f) (E.env F))
    (fun s => ∃ y, E.atPair (s 1) (s 0) y ∧ E.mem y (s 2)) (by int16410)
  refine ⟨B,?_⟩
  intro x u
  have m := (entry_lift e _ _ _).mpr (c.maps.1.2 _ (s _ u)).2
  rw [b]
  refine ⟨?_,fun z => ⟨(e.mem _ _).mpr u,_,m,z⟩⟩
  rintro ⟨_,_,i,l⟩
  have j := lift_map e c.maps.1
  have t := (map_at j i).symm.trans (map_at j m)
  unfold collapsed
  rw [← t]
  exact l

end IU13B2.Dyadic.InternalTree.Loom
