import B2StageCodes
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

structure stageList (V : ZFCModel.{0}) (E L : V.obj) : Prop where
  graph : ∃ A, V.Map E V.omega A
  row : ∀ i, V.mem i V.omega → V.Map (V.app E i) V.omega (V.app L i)
  reads : ∀ i, V.mem i V.omega → V.Onto (V.app E i) V.omega (V.app L i)

theorem moveAlphabet.list (m : moveAlphabet V D F) (lm : V.Map L V.omega U)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) D)
    (ne : ∀ i, V.mem i V.omega → ∃ a, V.mem a (V.app L i)) : ∃ E, stageList V E L := by
  obtain ⟨C,c⟩ := V.cartesian V.omega D
  obtain ⟨R,r⟩ := V.relate V.omega (V.power C) (push L (V.env V.omega))
    (fun s => ∃ A, V.atPair (s 2) (s 0) A ∧ V.Map (s 1) (s 3) A ∧
      ∀ y, V.mem y A → ∃ i, V.mem i (s 3) ∧ V.atPair (s 1) i y) (by sets16410)
  change V.Rel V.omega (V.power C) R (fun i g => ∃ A, V.atPair L i A ∧ V.Map g V.omega A ∧
      ∀ y, V.mem y A → ∃ n, V.mem n V.omega ∧ V.atPair g n y) at r
  obtain ⟨E,p,k⟩ := select r (by
    intro i u
    obtain ⟨a,b⟩ := ne i u
    obtain ⟨g,v,t,_⟩ := m.restrict (bd i u) b
    refine ⟨g,(V.laws.power_spec _ _).mpr ?_,_,(lm.2 _ u).2,v,?_⟩
    · intro z l
      obtain ⟨j,w,h⟩ := v.1 _ l
      exact (c _).mpr ⟨_,_,w,bd _ u _ (v.2 _ w).1,h⟩
    intro y l
    obtain ⟨j,w,rfl⟩ := t _ l
    exact ⟨_,w,(v.2 _ w).2⟩)
  have row i (u : V.mem i V.omega) : V.Map (V.app E i) V.omega (V.app L i) ∧
      V.Onto (V.app E i) V.omega (V.app L i) := by
    obtain ⟨A,t,b,g⟩ := k i u
    obtain ⟨_,_,l⟩ := lm.1 _ t
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
    refine ⟨b,?_⟩
    intro y a
    obtain ⟨j,w,r⟩ := g y a
    obtain ⟨_,_,q⟩ := b.1 _ r
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) q
    exact ⟨_,w,rfl⟩
  exact ⟨E,⟨_,p⟩,fun i w => (row i w).1,fun i w => (row i w).2⟩


end IU13B2.Dyadic.InternalTree.Loom
