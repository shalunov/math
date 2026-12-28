import WeftSockets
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

theorem socket_set (h : Count V X) (k : Count V Y) :
    ∃ A, Count V A ∧ sockets V X Y A := by
  obtain ⟨T,t⟩ := V.cartesian X Y
  obtain ⟨_,c,z⟩ := tag_set h V.empty
  obtain ⟨_,m,w⟩ := tag_set (count_product t h k) V.one
  obtain ⟨_,v,u⟩ := tag_set k V.two
  obtain ⟨_,a,b⟩ := count_union m v
  obtain ⟨A,y,q⟩ := count_union c a
  refine ⟨A,y,?_⟩
  intro i
  rw [q,z,b,w,u]
  refine or_congr Iff.rfl (or_congr ?_ Iff.rfl)
  constructor
  · rintro ⟨j,l,rfl⟩
    obtain ⟨p,d,e,f,rfl⟩ := (t _).mp l
    exact ⟨p,d,e,f,rfl⟩
  exact fun ⟨p,d,l,r,v⟩ => ⟨_,(t _).mpr ⟨p,d,l,r,rfl⟩,v⟩

def descends (V : ZFCModel.{0}) (δ p d : V.obj) :=
  ∃ α i γ j, p = V.ordered α i ∧ d = V.ordered γ j ∧ (γ = δ ∨ V.mem γ α)

def socketWire (V : ZFCModel.{0}) (δ X Y z o w i j : V.obj) :=
  (∃ p d t, V.mem p X ∧ V.mem d Y ∧ descends V δ p d ∧
    i = V.ordered z p ∧ t = V.ordered p d ∧ j = V.ordered o t) ∨
  (∃ p d t, V.mem p X ∧ V.mem d Y ∧ t = V.ordered p d ∧
    i = V.ordered o t ∧ j = V.ordered w d) ∨
  (∃ p, V.mem p X ∧ i = V.ordered w p ∧ j = V.ordered z p)

def socketBit (V : ZFCModel.{0}) (δ π f z o w i n : V.obj) :=
  (∃ t j, i = V.ordered o t ∧ V.atPair f i j ∧ Address V π o j n) ∨
    ∃ t j, i = V.ordered w t ∧ t = V.ordered δ j ∧ Address V π z j n

end IU13B2.Dyadic.InternalTree.Loom
