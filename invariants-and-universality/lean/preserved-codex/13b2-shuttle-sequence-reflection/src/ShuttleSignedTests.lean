import ShuttleCompressed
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

def ownSigned (V : ZFCModel.{0}) (A f Q₀ R₀ B k : V.obj) (G : Set V.obj)
    (e : Inclusion V E) (t : E.obj) :=
  let X := V.app f (C V)
  let Y := ownFilter V A f (segment V G R₀)
  E.mem t (C E) ∧ ∀ x y, V.mem x X → V.mem y X →
    rootValue V (V.app f Q₀) (V.app f R₀) Y x y →
      (V.atPair (V.app f B) x y ↔ testPoint E (e.j (V.app (V.app f k) x)) t)

def onHull (V : ZFCModel.{0}) (A Q₀ R₀ B k : V.obj) (G : Set V.obj)
    (e : Inclusion V E) (t : E.obj) :=
  E.mem t (C E) ∧ ∀ x y, V.mem x A → V.mem x (C V) → V.mem y (C V) →
    rootValue V Q₀ R₀ G x y → (V.atPair B x y ↔ testPoint E (e.j (V.app k x)) t)

theorem own_inputs (c : Collapse V H A U f forms) (n : V.mem (C V) A) :
    V.mem x (V.app f (C V)) ↔ V.mem x A ∧ V.mem x (C V) := by
  constructor
  · intro v
    obtain ⟨u,l,k,rfl⟩ := (c.graph.image n).mp v
    rw [c.real k l]
    exact ⟨l,k⟩
  rintro ⟨l,k⟩
  exact c.real k l ▸ (c.reflects l n).mpr k

theorem own_clause (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownApp ∈ forms) (b : V.mem B A) (n : V.mem (C V) A)
    (d : V.mem D A) (l : V.mem k A) (w : constraints V D) (u : V.Map k (C V) D)
    (x₀ : V.mem x A) (x₁ : V.mem x (C V)) (y₀ : V.mem y A) (y₁ : V.mem y (C V))
    {t : E.obj} (r : E.mem t (C E)) :
    (V.atPair (V.app f B) x y ↔ testPoint E (e.j (V.app (V.app f k) x)) t) ↔
    (V.atPair B x y ↔ testPoint E (e.j (V.app k x)) t) := by
  have v := c.graph_entry b x₀ y₀
  have eq := (map_down c h a u l n d).2 _ x₀ x₁
  have q := collapsed_point c (app_down c h a u l x₀ x₁) w (u.2 _ x₁).1 e r
  rw [c.real x₁ x₀,c.real y₁ y₀] at v
  rw [c.real x₁ x₀] at eq
  rw [eq,v,←q]

end IU13B2.Dyadic.InternalTree.Loom
