import WeftFrameEdges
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

def onward (V : ZFCModel.{0}) (A L U : V.obj) :=
  V.sub U A ∧ ∀ x, V.mem x U → ∃ y, V.mem y U ∧ V.atPair L x y

theorem port_next (H : Frame V δ X Y A f L K π) (l : onward V A L U)
    (m : V.mem p X) (x : V.mem (port V p) U) :
    ∃ d, V.mem d X ∧ V.mem (port V d) U ∧ descends V δ p d := by
  obtain ⟨i,a,r⟩ := l.2 _ x
  obtain ⟨d,b,t,rfl⟩ := (port_edge H m (l.1 _ a)).mp r
  obtain ⟨j,z,q⟩ := l.2 _ a
  obtain rfl := (mask_edge H m b (l.1 _ z)).mp q
  obtain ⟨k,y,f₀⟩ := l.2 _ z
  obtain ⟨c,rfl⟩ := (invert_edge H b (l.1 _ y)).mp f₀
  exact ⟨d,c,y,t⟩

theorem get_port (H : Frame V δ X Y A f L K π) (l : onward V A L U) (u : V.mem i U) :
    ∃ p, V.mem p X ∧ V.mem (port V p) U := by
  have inv (d) (b : V.mem d Y) (z : V.mem (invert V d) U) :
      V.mem d X ∧ V.mem (port V d) U := by
    obtain ⟨k,y,f₀⟩ := l.2 _ z
    obtain ⟨c,rfl⟩ := (invert_edge H b (l.1 _ y)).mp f₀
    exact ⟨c,y⟩
  rcases (H.all _).mp (l.1 _ u) with ⟨_,m,rfl⟩|⟨_,_,m,b,rfl⟩|⟨_,b,rfl⟩
  · exact ⟨_,m,u⟩
  · obtain ⟨j,z,q⟩ := l.2 _ u
    obtain rfl := (mask_edge H m b (l.1 _ z)).mp q
    exact ⟨_,inv _ b z⟩
  exact ⟨_,inv _ b u⟩

end IU13B2.Dyadic.InternalTree.Loom
