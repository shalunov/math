import WeftFrameWalk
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

theorem no_onward (H : Frame V δ X Y A f L K π) (l : onward V A L U) (u : V.mem i U) : False := by
  obtain ⟨R,b⟩ := V.cut δ (push U (push V.empty (V.env V.omega)))
    (fun s => ∃ p j, V.mem j (s 3) ∧ p = V.ordered (s 0) j ∧ V.atPair (s 1) (s 2) p)
    (by int16410)
  have z (p) (m : V.mem p X) (w : V.mem (port V p) U) :
      ∃ α j, V.mem α R ∧ p = V.ordered α j := by
    obtain ⟨α,j,t,k,rfl⟩ := (H.slots _).mp m
    exact ⟨α,j,(b _).mpr ⟨t,_,j,k,rfl,w⟩,rfl⟩
  obtain ⟨p,m,w⟩ := get_port H l u
  obtain ⟨_,_,q,_⟩ := z p m w
  obtain ⟨α,h,v⟩ := V.laws.foundation R (nonempty_set q)
  obtain ⟨t,_,j,k,rfl,w'⟩ := (b _).mp h
  have m' := (H.slots (V.ordered α j)).mpr ⟨α,j,t,k,rfl⟩
  obtain ⟨d,c,y,r⟩ := port_next H l m' w'
  obtain ⟨γ,k',g,rfl⟩ := z d c y
  rcases down_pairs.mp r with i'|i'
  · exact not_self (i' ▸ ((b _).mp g).1 : V.mem δ δ)
  exact v _ i' g

theorem frame_rank (H : Frame V δ X Y A f L K π) : ∃ R g, Circuit V A L R g := by
  have n : ¬∃ b, Branch V A L b := by
    rintro ⟨b,m,w⟩
    obtain ⟨U,c⟩ := image_graph m
    obtain ⟨h,_,q⟩ := c (refl_bound V _)
    have j (i) (k : V.mem i V.omega) := (q _).mpr ⟨i,k,rfl⟩
    refine no_onward H ⟨h,?_⟩ (j _ V.laws.infinity.1.1)
    intro x l
    obtain ⟨i,k,rfl⟩ := (q _).mp l
    exact ⟨_,j _ (V.laws.infinity.1.2 _ k),w i k⟩
  obtain ⟨R,g,t⟩ := (ranking V _ _).mp n
  exact ⟨R,g,H.small,t⟩

end IU13B2.Dyadic.InternalTree.Loom
