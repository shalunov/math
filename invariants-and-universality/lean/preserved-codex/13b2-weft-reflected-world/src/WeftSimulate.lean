import WeftCouple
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

theorem simulate (H : Frame V δ X Y A f L K π) (p : Positions V A₁ L₁ δ X g)
    (u : selected V A₁ L₁ K₁ δ X Y g D) (q : programmed V X Y f D z)
    (r : V.mem t (C V)) (j : JoinBits V π x z t) (l : V.mem x (C V))
    (v : Settled V A L K t A F) (b : copyBack V A₁ F₁ g F) :
    Settled V A₁ L₁ K₁ x A₁ F₁ := by
  refine ⟨⟨refl _,fun _ _ _ i _ => i⟩,?_⟩
  intro i m
  have y := (p.graph.2 _ m).1
  apply (b _ m).trans
  apply (installed H y r j q v).trans
  constructor
  · intro inc
    constructor
    · rintro ⟨n,n₀,k⟩
      have t₀ := (V.laws.power_spec _ _).mp l _ n₀
      have h := outer_slot H t₀
      have e : descends V δ (V.app g i) (V.ordered δ n) := by
        obtain ⟨_,_,_,_,t'⟩ := (H.slots _).mp y
        rw [t',down_pairs]
        exact .inl rfl
      exact inc ⟨_,h,e,(chosen_edge p u m h).mpr (.inr ⟨_,t₀,rfl,k⟩),
        fun s => (invert_inputs H t₀ r v j).mp s n₀⟩
    rintro ⟨i',c,k,t'⟩
    have a := (p.graph.2 _ c).1
    have h := inner_slot H a
    exact inc ⟨_,h,p.lower _ _ m c k,
      (chosen_edge p u m h).mpr (.inl ⟨_,c,(p.graph.2 _ c).2,k⟩),
      fun s => (invert_ports H a r v).mp s ((b _ c).mp t')⟩
  rintro ⟨k,w⟩ ⟨d,y',_,e,t'⟩
  rcases (chosen_edge p u m y').mp e with ⟨i',c,h,a⟩|⟨n,n',rfl,a⟩
  · obtain rfl := map_at p.graph h
    exact t' ((invert_ports H (p.graph.2 _ c).1 r v).mpr fun s => w ⟨_,c,a,(b _ c).mpr s⟩)
  exact t' ((invert_inputs H n' r v j).mpr fun s => k ⟨_,s,a⟩)

end IU13B2.Dyadic.InternalTree.Loom
