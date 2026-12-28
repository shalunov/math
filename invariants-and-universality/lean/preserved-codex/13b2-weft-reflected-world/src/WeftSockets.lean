import WeftBorelCircuit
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

def port (V : ZFCModel.{0}) (p : V.obj) := V.ordered V.empty p
def mask (V : ZFCModel.{0}) (p d : V.obj) := V.ordered V.one (V.ordered p d)
def invert (V : ZFCModel.{0}) (d : V.obj) := V.ordered V.two d

theorem zero_ne_one (V : ZFCModel.{0}) : V.empty ≠ V.one := by
  have m : V.mem V.empty V.one := (V.mem_succ _ _).mpr (.inr rfl)
  exact fun h => V.laws.empty_spec _ (h.symm ▸ m : V.mem V.empty V.empty)

theorem zero_ne_two (V : ZFCModel.{0}) : V.empty ≠ V.two := by
  have m : V.mem V.one V.two := (V.mem_succ _ _).mpr (.inr rfl)
  exact fun h => V.laws.empty_spec _ (h.symm ▸ m : V.mem V.one V.empty)

theorem one_ne_two (V : ZFCModel.{0}) : V.one ≠ V.two := by
  have m : V.mem V.one V.two := (V.mem_succ _ _).mpr (.inr rfl)
  exact fun h => not_self (h.symm ▸ m : V.mem V.one V.one)

def sockets (V : ZFCModel.{0}) (X Y A : V.obj) :=
  ∀ i, V.mem i A ↔ (∃ p, V.mem p X ∧ i = port V p) ∨
    (∃ p d, V.mem p X ∧ V.mem d Y ∧ i = mask V p d) ∨ (∃ d, V.mem d Y ∧ i = invert V d)

theorem tag_set (h : Count V X) (x : V.obj) :
    ∃ B, Count V B ∧ ∀ t, V.mem t B ↔ ∃ p, V.mem p X ∧ t = V.ordered x p := by
  obtain ⟨B,b⟩ := V.cartesian (V.singleton x) X
  refine ⟨B,count_product b (single_count V x) h,?_⟩
  intro t
  apply (b t).trans
  constructor
  · rintro ⟨i,p,c,y,rfl⟩
    have e := (V.laws.pair_spec _ _ _).mp c
    rcases e with rfl|rfl <;> exact ⟨_,y,rfl⟩
  exact fun ⟨p,c,r⟩ => ⟨_,_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),c,r⟩

end IU13B2.Dyadic.InternalTree.Loom
