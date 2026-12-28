import WeftNumberCircuit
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

theorem numbered_rank (c : Circuit V A L R f) (h : numbered V A L K g L' K') :
    ∃ v, Circuit V V.omega L' R v := by
  obtain ⟨_,w⟩ := V.relate V.omega R (push g (V.env f))
    (fun s => ∃ a, V.atPair (s 2) (s 0) a ∧ V.atPair (s 3) a (s 1)) (by int16410)
  change V.Rel V.omega R _ (fun i y => ∃ a, V.atPair g i a ∧ V.atPair f a y) at w
  obtain ⟨v,m,d⟩ := select w (fun _ i => by
    have k := h.1.2 _ i
    have j := c.2.1.2 _ k.1
    exact ⟨_,j.1,_,k.2,j.2⟩)
  have b (x) (i : V.mem x V.omega) : V.app v x = V.app f (V.app g x) := by
    obtain ⟨_,p,q⟩ := d _ i
    rw [map_at h.1 p,map_at c.2.1 q]
  refine ⟨v,refl_bound V _,m,?_⟩
  intro i j a u l
  rw [b _ a,b _ u]
  exact c.2.2 _ _ (h.1.2 _ a).1 (h.1.2 _ u).1 ((h.2.2.1.2 _ _ a u).mp l)

theorem numbered_values (h : numbered V A L K g L' K') (v : Settled V A L K t A F)
    (r : V.mem t (C V)) : ∃ U, Settled V V.omega L' K' t V.omega U ∧
      ∀ i, V.mem i V.omega → (V.mem i U ↔ V.mem (V.app g i) F) := by
  obtain ⟨U,w⟩ := inverse V V.omega g F
  have e := (pulls_iff h.1).mp w
  have b (i) (m : V.mem i V.omega) := (e i).trans (and_iff_right m)
  refine ⟨U,⟨⟨refl _,fun _ _ _ i _ => i⟩,?_⟩,b⟩
  intro i m
  apply (b _ m).trans
  apply (v.2 _ (h.1.2 _ m).1).trans
  refine and_congr (not_congr (exists_congr fun _ => and_congr_right fun a =>
    (h.2.2.2.2 _ _ m ((V.laws.power_spec _ _).mp r _ a)).symm)) (not_congr ?_)
  constructor
  · rintro ⟨j,k,l,o⟩
    obtain ⟨u,a,rfl⟩ := h.2.1 _ k
    exact ⟨u,a,(h.2.2.1.2 _ _ m a).mpr l,(b _ a).mpr o⟩
  rintro ⟨u,a,l,o⟩
  exact ⟨_,(h.1.2 _ a).1,(h.2.2.1.2 _ _ m a).mp l,(b _ a).mp o⟩

end IU13B2.Dyadic.InternalTree.Loom
