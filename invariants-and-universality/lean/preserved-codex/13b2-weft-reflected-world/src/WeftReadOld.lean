import WeftAllColumns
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

theorem old_address (e : Inclusion V E) (π i j n : V.obj) :
    Address E (e.j π) (e.j i) (e.j j) (e.j n) ↔ Address V π i j n := by
  rw [address_iff,address_iff,←e.ordered,e.graph]

theorem old_bit (e : Inclusion V E) (π z k n : V.obj) :
    Bit E (e.j π) (e.j z) (e.j k) (e.j n) ↔ Bit V π z k n := by
  constructor
  · rintro ⟨_,m,b⟩
    obtain ⟨_,h,rfl⟩ := (e.members _ _).mp m
    exact ⟨_,h,(old_address e _ _ _ _).mp b⟩
  rintro ⟨_,m,b⟩
  exact ⟨_,(e.mem _ _).mpr m,(old_address e _ _ _ _).mpr b⟩

theorem old_pair_row (e : Inclusion V E) (d : Grid V π) (z k i j : V.obj) :
    pairRow E (e.j π) (e.j z) (e.j k) (e.j i) (e.j j) ↔ pairRow V π z k i j := by
  constructor
  · rintro ⟨_,a,b⟩
    obtain ⟨_,_,_,_,rfl⟩ := pair_origin e d.choose_spec.2.1 (address_iff.mp a)
    exact ⟨_,(old_address e _ _ _ _).mp a,(old_bit e _ _ _ _).mp b⟩
  rintro ⟨_,a,b⟩
  exact ⟨_,(old_address e _ _ _ _).mpr a,(old_bit e _ _ _ _).mpr b⟩

theorem branch_up (e : Inclusion V E) (b : Branch V V.omega L f) :
    Branch E E.omega (e.j L) (e.j f) := by
  have y := lift_map e b.1
  rw [e.natural] at y
  refine ⟨y,?_⟩
  intro n m
  obtain ⟨i,c,rfl⟩ := (digit e _).mp m
  rw [←e.succ,lift_app e b.1 c,lift_app e b.1 (V.laws.infinity.1.2 _ c),e.graph]
  exact b.2 _ c

end IU13B2.Dyadic.InternalTree.Loom
