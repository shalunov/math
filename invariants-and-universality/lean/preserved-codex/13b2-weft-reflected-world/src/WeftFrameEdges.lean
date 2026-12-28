import WeftFrameUp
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

theorem port_edge (H : Frame V δ X Y A f L K π) (m : V.mem p X) (a : V.mem i A) :
    V.atPair L (port V p) i ↔ ∃ d, V.mem d Y ∧ descends V δ p d ∧ i = mask V p d := by
  apply (H.wires.2 _ _ (socket_port H.all m) a).trans
  constructor
  · rintro (⟨p',d,t,_,b,c,l,rfl,r⟩|⟨_,_,_,_,_,_,l,_⟩|⟨_,_,l,_⟩)
    · obtain rfl := (ordered_inj (M := V) l).2
      exact ⟨_,b,c,r⟩
    · exact (zero_ne_one V (ordered_inj (M := V) l).1).elim
    exact (zero_ne_two V (ordered_inj (M := V) l).1).elim
  rintro ⟨_,b,c,rfl⟩
  exact .inl ⟨_,_,_,m,b,c,rfl,rfl,rfl⟩

theorem mask_edge (H : Frame V δ X Y A f L K π) (m : V.mem p X) (b : V.mem d Y) (a : V.mem i A) :
    V.atPair L (mask V p d) i ↔ i = invert V d := by
  apply (H.wires.2 _ _ (socket_row H.all m b) a).trans
  constructor
  · rintro (⟨_,_,_,_,_,_,l,_,_⟩|⟨_,_,_,_,_,rfl,l,r⟩|⟨_,_,l,_⟩)
    · exact (zero_ne_one V (ordered_inj (M := V) l).1.symm).elim
    · obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (ordered_inj (M := V) l).2
      exact r
    exact (one_ne_two V (ordered_inj (M := V) l).1).elim
  exact fun r => .inr (.inl ⟨_,_,_,m,b,rfl,rfl,r⟩)

theorem invert_edge (H : Frame V δ X Y A f L K π) (b : V.mem d Y) (a : V.mem i A) :
    V.atPair L (invert V d) i ↔ V.mem d X ∧ i = port V d := by
  apply (H.wires.2 _ _ (socket_neg H.all b) a).trans
  constructor
  · rintro (⟨_,_,_,_,_,_,l,_,_⟩|⟨_,_,_,_,_,_,l,_⟩|⟨_,m,l,r⟩)
    · exact (zero_ne_two V (ordered_inj (M := V) l).1.symm).elim
    · exact (one_ne_two V (ordered_inj (M := V) l).1.symm).elim
    obtain rfl := (ordered_inj (M := V) l).2
    exact ⟨m,r⟩
  exact fun ⟨m,r⟩ => .inr (.inr ⟨_,m,rfl,r⟩)

end IU13B2.Dyadic.InternalTree.Loom
