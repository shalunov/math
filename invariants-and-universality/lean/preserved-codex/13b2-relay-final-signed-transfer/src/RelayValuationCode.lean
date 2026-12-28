import RelayAllTargets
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

def graphEvaluation (V : ZFCModel.{0}) (U F R g : V.obj) :=
  (∀ t, V.mem t g → ∃ x y, V.mem x U ∧ V.mem y R ∧ t = V.ordered x y) ∧
  (∀ x y z, V.atPair g x y → V.atPair g x z → y = z) ∧
  (∀ x, V.mem x U → ∃ y, V.mem y R ∧ V.atPair g x y) ∧
  ∀ x y, V.mem x U → V.atPair g x y →
    ∀ v, V.mem v y ↔ ∃ u, Read.Live V F x u ∧ V.atPair g u v

theorem ge_fo (U F R g : Nat) :
    Uniform (fun V s => graphEvaluation V (s U) (s F) (s R) (s g)) := by
  unfold graphEvaluation Read.Live
  packetFO

theorem ge_iff (t : V.isTrans U) :
    graphEvaluation V U F R g ↔ Read.Evaluation V U F R g := by
  constructor
  · rintro ⟨c,b,d,m⟩
    have val (x y) (i : V.atPair g x y) := V.laws.application _ _ _ i
      (fun _ l => b _ _ _ l i)
    have a : V.Map g U R := by
      constructor
      · intro x i
        obtain ⟨_,_,k,_,rfl⟩ := c _ i
        exact ⟨_,k,congrArg (V.ordered _) (val _ _ i).symm⟩
      intro x i
      obtain ⟨_,y,j⟩ := d _ i
      rw [val _ _ j]
      exact ⟨y,j⟩
    refine ⟨t,a,fun x i v => (m x _ i (a.2 _ i).2 _).trans ?_⟩
    constructor
    · exact fun ⟨_,u,k⟩ => ⟨_,u,val _ _ k⟩
    rintro ⟨_,u,rfl⟩
    exact ⟨_,u,(a.2 _ (Read.stays t i u)).2⟩
  intro h
  have m := h.map
  refine ⟨?_,fun _ _ _ j k => (map_at m j).symm.trans (map_at m k),
    fun _ j => ⟨_,m.2 _ j⟩,?_⟩
  · intro x i
    obtain ⟨_,u,rfl⟩ := m.1 _ i
    exact ⟨_,_,u,(m.2 _ u).1,rfl⟩
  intro x y i j v
  rw [← map_at m j,h.rule _ i]
  constructor
  · rintro ⟨_,u,rfl⟩
    exact ⟨_,u,(m.2 _ (Read.stays t i u)).2⟩
  exact fun ⟨_,u,k⟩ => ⟨_,u,map_at m k⟩

end IU13B2.Dyadic.InternalTree.Loom
