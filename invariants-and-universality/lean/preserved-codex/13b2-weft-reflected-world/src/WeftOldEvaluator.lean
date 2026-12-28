import WeftUniversal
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

theorem universal_level (b : V.mem δ V.omegaOne) (d : Grid V π) :
    ∃ A L K R f, Circuit V A L R f ∧
      ∀ {E : ZFCModel.{0}} (e : Inclusion V E) {A₁ L₁ g i : E.obj},
        Circuit E A₁ L₁ (e.j δ) g → E.mem i A₁ → ∀ K₁ : E.obj,
          ∃ p z, V.mem p A ∧ E.mem z (C E) ∧ ∀ x, E.mem x (C E) →
            (Lit E A₁ L₁ K₁ x i ↔ pairedTest E (e.j A) (e.j L) (e.j K) (e.j π) (e.j p) x z) := by
  obtain ⟨_,_,_,_,_,K,H⟩ := make_frame (below_one b) d
  obtain ⟨R,f,r⟩ := frame_rank H
  refine ⟨_,_,K,_,_,r,?_⟩
  intro E e A₁ L₁ g i c m K₁
  obtain ⟨p,z,u,v,w⟩ := universal_frame (frame_up H e) c m K₁
  obtain ⟨_,t,rfl⟩ := (e.members _ _).mp u
  exact ⟨_,z,t,v,w⟩

theorem old_evaluator (e : Inclusion V E) (o : e.j V.omegaOne = E.omegaOne) (d : Grid V π)
    {B : E.obj} (h : BorelC E B) :
    ∃ A L K R f p z, Circuit V A L R f ∧ V.mem p A ∧ E.mem z (C E) ∧
      ∀ x, E.mem x (C E) →
        (E.mem x B ↔ pairedTest E (e.j A) (e.j L) (e.j K) (e.j π) (e.j p) x z) := by
  obtain ⟨_,_,K₁,_,δ,_,b,w,m,t⟩ := circuit_of_borel h
  rw [←o] at b
  obtain ⟨_,k,rfl⟩ := (e.members _ _).mp b
  obtain ⟨_,_,K,_,_,r,u⟩ := universal_level k d
  obtain ⟨_,_,y,v,a⟩ := u e w m K₁
  exact ⟨_,_,K,_,_,_,_,r,y,v,fun x i => (t x i).trans (a x i)⟩

end IU13B2.Dyadic.InternalTree.Loom
