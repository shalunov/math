import ShuttleCommon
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

structure Renames (V : ZFCModel.{0}) (X L K Y L' K' g : V.obj) : Prop where
  total : ∀ i, V.mem i X → ∃ j, V.mem j Y ∧ V.atPair g i j
  onto : ∀ j, V.mem j Y → ∃ i, V.mem i X ∧ V.atPair g i j
  unique : ∀ i j k, V.mem i X → V.mem j Y → V.mem k Y → V.atPair g i j → V.atPair g i k → j = k
  exactPair : ∀ i j k, V.mem i X → V.mem j X → V.mem k Y → V.atPair g i k → V.atPair g j k → i = j
  edge : ∀ i j x y, V.mem i X → V.mem j X → V.mem x Y → V.mem y Y →
    V.atPair g i x → V.atPair g j y → (V.atPair L i j ↔ V.atPair L' x y)
  bit : ∀ i x n, V.mem i X → V.mem x Y → V.mem n V.omega → V.atPair g i x →
    (V.atPair K i n ↔ V.atPair K' x n)

theorem Renames.up (r : Renames V X L K Y L' K' g) (e : Inclusion V E) :
    Renames E (e.j X) (e.j L) (e.j K) (e.j Y) (e.j L') (e.j K') (e.j g) := by
  constructor
  · intro i a
    obtain ⟨i',b,rfl⟩ := (e.members _ _).mp a
    obtain ⟨j,c,d⟩ := r.total _ b
    exact ⟨_,(e.mem _ _).mpr c,(e.graph _ _ _).mpr d⟩
  · intro i a
    obtain ⟨i',b,rfl⟩ := (e.members _ _).mp a
    obtain ⟨j,c,d⟩ := r.onto _ b
    exact ⟨_,(e.mem _ _).mpr c,(e.graph _ _ _).mpr d⟩
  · intro i j k a b c
    obtain ⟨_,u,rfl⟩ := (e.members _ _).mp a
    obtain ⟨_,v,rfl⟩ := (e.members _ _).mp b
    obtain ⟨_,w,rfl⟩ := (e.members _ _).mp c
    rw [e.graph,e.graph]
    exact fun h l => congrArg e.j (r.unique _ _ _ u v w h l)
  · intro i j k a b c
    obtain ⟨_,u,rfl⟩ := (e.members _ _).mp a
    obtain ⟨_,v,rfl⟩ := (e.members _ _).mp b
    obtain ⟨_,w,rfl⟩ := (e.members _ _).mp c
    rw [e.graph,e.graph]
    exact fun h l => congrArg e.j (r.exactPair _ _ _ u v w h l)
  · intro i j x y a b c d
    obtain ⟨_,u,rfl⟩ := (e.members _ _).mp a
    obtain ⟨_,v,rfl⟩ := (e.members _ _).mp b
    obtain ⟨_,w,rfl⟩ := (e.members _ _).mp c
    obtain ⟨_,q,rfl⟩ := (e.members _ _).mp d
    rw [e.graph,e.graph,e.graph,e.graph]
    exact r.edge _ _ _ _ u v w q
  intro i x n a b c
  rw [←e.natural] at c
  obtain ⟨_,u,rfl⟩ := (e.members _ _).mp a
  obtain ⟨_,v,rfl⟩ := (e.members _ _).mp b
  obtain ⟨_,w,rfl⟩ := (e.members _ _).mp c
  rw [e.graph,e.graph,e.graph]
  exact r.bit _ _ _ u v w

end IU13B2.Dyadic.InternalTree.Loom
