import WeftNumberLift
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

theorem numbered_up (h : numbered V A L K g L' K') (e : Inclusion V E) :
    numbered E (e.j A) (e.j L) (e.j K) (e.j g) (e.j L') (e.j K') := by
  have y := lift_map e h.1
  rw [e.natural] at y
  have p {R : V.obj} {Q : V.obj → V.obj → Prop} (w : V.Rel V.omega V.omega R Q) :=
    (relation_lift e (γ := fun i j => E.atPair (e.j R) i j)
      (α := fun i j => V.atPair R i j) (L := R) (X := V.omega) (Y := V.omega)
      ⟨w.1,fun _ _ _ _ => Iff.rfl⟩ (e.graph R)).1
  refine ⟨y,?_,⟨?_,?_⟩,?_,?_⟩
  · intro x i
    obtain ⟨u,w,rfl⟩ := (e.members _ _).mp i
    obtain ⟨n,t,rfl⟩ := h.2.1 _ w
    exact ⟨_,(digit e _).mpr ⟨n,t,rfl⟩,lift_app e h.1 t⟩
  · rw [←e.natural]
    exact p h.2.2.1
  · intro i j b c
    obtain ⟨_,s,rfl⟩ := (digit e _).mp b
    obtain ⟨_,t,rfl⟩ := (digit e _).mp c
    simp only [lift_app e h.1 s,lift_app e h.1 t,e.graph]
    exact h.2.2.1.2 _ _ s t
  · rw [←e.natural]
    exact p h.2.2.2
  intro i j b c
  obtain ⟨_,s,rfl⟩ := (digit e _).mp b
  obtain ⟨_,t,rfl⟩ := (digit e _).mp c
  simp only [lift_app e h.1 s,e.graph]
  exact h.2.2.2.2 _ _ s t

theorem numbered_at (c : Circuit V A L R f) (h : numbered V A L K g L' K')
    (m : V.mem i V.omega) (r : V.mem t (C V)) :
    Lit V V.omega L' K' t i ↔ Lit V A L K t (V.app g i) := by
  obtain ⟨_,q⟩ := numbered_rank c h
  obtain ⟨_,s,_⟩ := solved c K t
  obtain ⟨_,u,e⟩ := numbered_values h s r
  exact (settled_iff q u m).symm.trans ((e _ m).trans (settled_iff c s (h.1.2 _ m).1))

end IU13B2.Dyadic.InternalTree.Loom
