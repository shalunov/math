import WeftSimulate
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

theorem settled_iff (h : Circuit V A L R f) (v : Settled V A L K t A F)
    (i₀ : V.mem i A) : V.mem i F ↔ Lit V A L K t i := by
  refine ⟨fun b => ⟨A,F,v,i₀,b⟩,?_⟩
  rintro ⟨_,_,t',y,w⟩
  exact (together h v t' i₀ y).mpr w

theorem universal_frame (H : Frame V δ X Y A f L K π) (w : Circuit V A₁ L₁ δ g₀)
    (m : V.mem i A₁) (K₁ : V.obj) :
    ∃ p z, V.mem p A ∧ V.mem z (C V) ∧ ∀ x, V.mem x (C V) →
      (Lit V A₁ L₁ K₁ x i ↔ pairedTest V A L K π p x z) := by
  obtain ⟨_,_,a⟩ := frame_rank H
  obtain ⟨g,b⟩ := take_positions H.slots w
  obtain ⟨D,u⟩ := select_edges V A₁ L₁ K₁ δ X Y g
  obtain ⟨z,c,q⟩ := program_masks H D
  have h := socket_port H.all (b.graph.2 _ m).1
  refine ⟨_,z,h,c,?_⟩
  intro x l
  have e (t) (r : V.mem t (C V)) (j : JoinBits V π x z t) :
      Lit V A₁ L₁ K₁ x i ↔ Lit V A L K t (port V (V.app g i)) := by
    obtain ⟨F,v,_⟩ := solved a K t
    obtain ⟨F₁,d⟩ := copy_back b.graph F
    have s := simulate H b u q r j l v d
    exact (settled_iff w s m).symm.trans ((d _ m).trans (settled_iff a v h))
  constructor
  · intro t'
    obtain ⟨t,r,j⟩ := join_bits H.grid x z
    exact ⟨t,r,j,(e _ r j).mp t'⟩
  rintro ⟨_,r,j,t'⟩
  exact (e _ r j).mpr t'

end IU13B2.Dyadic.InternalTree.Loom
