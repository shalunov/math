import RelayInternalFailure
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

def bothWays (V : ZFCModel.{0}) (A : V.obj) :=
  (∀ g x, V.mem g A → V.mem x A → (∃ y, V.atPair g x y) →
    ∃ y, V.mem y A ∧ V.atPair g x y) ∧
  ∀ g y, V.mem g A → V.mem y A → (∃ x, V.atPair g x y) →
    ∃ x, V.mem x A ∧ V.atPair g x y

theorem needWays (V : ZFCModel.{0}) : Needs V (bothWays V) := by
  have a := needsFour (V := V) (fun g x _ _ y => V.atPair g x y) (D.atPair V 1 2 0)
  have b := needsFour (V := V) (fun g y _ _ x => V.atPair g x y) (D.atPair V 1 0 2)
  apply (a.both b).gives
  exact fun A h => ⟨fun _ _ i j => h.1 _ _ _ _ i j i j,fun _ _ i j => h.2 _ _ _ _ i j i j⟩

theorem bothWays.app (d : bothWays V A) (m : V.Map g X Y) (b : V.mem g A)
    (i : V.mem x A) (a : V.mem x X) : V.mem (V.app g x) A := by
  obtain ⟨y,t,u⟩ := d.1 g x b i ⟨_,(m.2 x a).2⟩
  rw [map_at m u]
  exact t

theorem shrink_trans (c : Collapse V H A U f l) (k : V.mem T A) (t : V.isTrans T) :
    V.isTrans (V.app f T) := by
  intro x m y n
  obtain ⟨_,a,b,rfl⟩ := (c.graph.image k).mp m
  obtain ⟨_,i,j,rfl⟩ := (c.graph.image a).mp n
  exact (c.graph.image k).mpr ⟨_,i,t _ b _ j,rfl⟩

theorem shrink_ordinal (c : Collapse V H A U f l) (k : V.mem α A) (t : V.Ordinal α) :
    V.Ordinal (V.app f α) := by
  refine ⟨shrink_trans c k t.1,?_,?_⟩
  · intro x m
    obtain ⟨_,a,b,rfl⟩ := (c.graph.image k).mp m
    exact shrink_trans c a (t.2.1 _ b)
  intro x y m n
  obtain ⟨_,a,b,rfl⟩ := (c.graph.image k).mp m
  obtain ⟨_,i,j,rfl⟩ := (c.graph.image k).mp n
  rw [c.reflects a i,c.reflects i a]
  exact (t.2.2 _ _ b j).imp (congrArg (V.app f)) id

theorem shrink_sub (c : Collapse V H A U f l) (k : V.mem X A) (w : V.mem Y A) (t : V.sub X Y) :
    V.sub (V.app f X) (V.app f Y) := by
  intro x m
  obtain ⟨_,a,b,rfl⟩ := (c.graph.image k).mp m
  exact (c.reflects a w).mpr (t _ b)

end IU13B2.Dyadic.InternalTree.Loom
