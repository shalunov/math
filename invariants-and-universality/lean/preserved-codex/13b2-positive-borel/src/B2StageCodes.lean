import B2OldDiagram
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

theorem moveAlphabet.onto (m : moveAlphabet V D F) : V.Onto F V.omega D := by
  obtain ⟨R,h⟩ := V.relate D D (V.env D) (fun s => s 0 = s 1) (by int16410)
  obtain ⟨I,L,i,l,p⟩ := m.2 D R (fun x u => ⟨x,u,(h.2 _ _ u u).mpr rfl⟩)
  intro x u
  obtain ⟨_,r,k⟩ := p _ u
  exact ⟨_,(i.2 _ u).1,r.symm.trans ((h.2 _ _ u (l.2 _ u).1).mp k).symm⟩

theorem moveAlphabet.restrict (m : moveAlphabet V D F) (s : V.sub A D) (b : V.mem a A) :
    ∃ g, V.Map g V.omega A ∧ V.Onto g V.omega A ∧
      ∀ i, V.mem i V.omega → (V.mem (V.app F i) A → V.app g i = V.app F i) ∧
        (¬V.mem (V.app F i) A → V.app g i = a) := by
  obtain ⟨R,h⟩ := V.relate V.omega A (push F (push A (V.env a)))
    (fun s => ∃ z, V.atPair (s 2) (s 0) z ∧ (V.mem z (s 3) → s 1 = z) ∧
        (¬V.mem z (s 3) → s 1 = s 4)) (by int16410)
  change V.Rel V.omega A R (fun i y => ∃ z, V.atPair F i z ∧
    (V.mem z A → y = z) ∧ (¬V.mem z A → y = a)) at h
  obtain ⟨g,t,w⟩ := select h (by
    intro i u₀
    have p := (m.1.2 _ u₀).2
    by_cases u : V.mem (V.app F i) A
    · exact ⟨_,u,_,p,fun _ => rfl,fun v => (v u).elim⟩
    exact ⟨_,b,_,p,fun v => (u v).elim,fun _ => rfl⟩)
  have eq i (p : V.mem i V.omega) :
      (V.mem (V.app F i) A → V.app g i = V.app F i) ∧
      (¬V.mem (V.app F i) A → V.app g i = a) := by
    obtain ⟨z,k,r⟩ := w i p
    obtain ⟨_,_,u⟩ := m.1.1 _ k
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) u
    exact r
  refine ⟨g,t,?_,eq⟩
  intro y u
  obtain ⟨i,c,rfl⟩ := m.onto _ (s _ u)
  exact ⟨i,c,(eq _ c).1 u⟩


end IU13B2.Dyadic.InternalTree.Loom
