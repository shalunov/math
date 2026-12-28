import WeftFrameRank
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

theorem left_row (d : Grid V π) (h : JoinBits V π x z t) (m : V.mem n V.omega) :
    Bit V π t V.empty n ↔ V.mem n x := by
  constructor
  · rintro ⟨_,v,w⟩
    rcases (h _).mp v with ⟨_,r,a⟩|⟨_,_,a⟩
    · exact (d.unique a w).2 ▸ r
    exact (zero_ne_one V (d.unique w a).1).elim
  intro u
  obtain ⟨_,_,a⟩ := d.total V.laws.infinity.1.1 m
  exact ⟨_,(h _).mpr (.inl ⟨_,u,a⟩),a⟩

theorem right_row (d : Grid V π) (h : JoinBits V π x z t) (m : V.mem n V.omega) :
    Bit V π t V.one n ↔ V.mem n z := by
  constructor
  · rintro ⟨_,v,w⟩
    rcases (h _).mp v with ⟨_,_,a⟩|⟨_,r,a⟩
    · exact (zero_ne_one V (d.unique a w).1).elim
    exact (d.unique a w).2 ▸ r
  intro u
  obtain ⟨_,_,a⟩ := d.total (V.laws.infinity.1.2 _ V.laws.infinity.1.1) m
  exact ⟨_,(h _).mpr (.inr ⟨_,u,a⟩),a⟩

theorem port_state (H : Frame V δ X Y A f L K π) (m : V.mem p X) (r : V.mem t (C V))
    (v : Settled V A L K t A F) : V.mem (port V p) F ↔
    ¬ ∃ d, V.mem d Y ∧ descends V δ p d ∧ V.mem (mask V p d) F := by
  have u := socket_port H.all m
  apply (v.2 _ u).trans
  refine (and_iff_right ?_).trans (not_congr ?_)
  · rintro ⟨i,b,c⟩
    rcases (H.bits.2 _ _ u ((V.laws.power_spec _ _).mp r _ b)).mp c with ⟨_,_,e,_⟩|⟨_,_,e,_⟩
    · exact zero_ne_one V (ordered_inj (M := V) e).1
    exact zero_ne_two V (ordered_inj (M := V) e).1
  constructor
  · rintro ⟨i,b,c,d⟩
    obtain ⟨_,y,l,rfl⟩ := (port_edge H m b).mp c
    exact ⟨_,y,l,d⟩
  rintro ⟨_,b,c,d⟩
  have q := socket_row H.all m b
  exact ⟨_,q,(port_edge H m q).mpr ⟨_,b,c,rfl⟩,d⟩

end IU13B2.Dyadic.InternalTree.Loom
