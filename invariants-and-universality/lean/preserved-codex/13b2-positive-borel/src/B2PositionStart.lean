import B2IssuerRoot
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

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

theorem diagonal_arrow_fixed (g : OriginalTreeDiagram V L I J F)
    (iw : V.mem i V.omega) (s : StageArrow V J i i f) (ax : V.mem x (V.app L i)) :
    V.app f x = x := by
  have e : TreeStep V I i i := .inl rfl
  have k := g.admissible i i f iw iw e s
  have h := g.cocycle _ _ _ _ _ _ iw iw iw e e s s s x ax
  exact (k.2.1 x (V.app f x) ax (k.1.2 _ ax).1 h).symm

theorem copy_at_start (g : OriginalTreeDiagram V L I J F) (p : V.Map π (V.app L V.empty) Q)
    (c₀ : CopyPosition V L I J π Q V.empty c) : c = π := by
  obtain ⟨f,h⟩ := g.arrow _ _ c₀.1 c₀.1 (.inl rfl)
  apply V.map_ext c₀.2.2.1.1 p
  intro x l
  have q := c₀.2.2.2 f x h l
  rw [diagonal_arrow_fixed g c₀.1 h l] at q
  exact (map_at p q).symm

theorem localMove.begins (a : localMove V δ W H κ ℓ θ R Y j (V.app L V.empty))
    (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U) :
    ∃ π, Elementary V (V.app L V.empty) (V.app j (V.app L V.empty)) π ∧
      V.sub π j ∧ ∀ {M : ZFCModel.{0}} (ι : Inclusion V M) c,
      CopyPosition M (ι.j L) (ι.j I) (ι.j J) (ι.j π) (ι.j (V.app j (V.app L V.empty))) (ι.j V.empty) c →
      NominalOldStep ι (V.app L V.empty) a.T a.f (ι.j (V.app j (V.app L V.empty))) c := by
  obtain ⟨π,k,s,h⟩ := a.root
  refine ⟨π,k,s,?_⟩
  intro M ι c r
  have m := lift_map ι k.1
  rw [← lift_app ι lm V.laws.infinity.1.1,ι.zero] at m
  rw [ι.zero] at r
  have u := actual_inclusion_original_tree ι orig lm tr
  rw [copy_at_start u m r]
  exact (h ι).1


end IU13B2.Dyadic.InternalTree.Loom
