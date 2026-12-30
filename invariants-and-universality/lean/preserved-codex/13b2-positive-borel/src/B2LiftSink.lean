import B2LiftRank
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

theorem copySink.old_arrow (s : copySink N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀
    (ι.j B) (ι.j i) s₀)
    (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U)
    (iw : V.mem i V.omega) (jw : V.mem j V.omega) (jb : V.mem j B)
    (ij : V.atPair I i j) (ff : StageArrow V J i j f) :
    noSquare ι (V.app L i) (V.app L j) f Q₀ s₀ ∧
      ¬NominalOldStep ι (V.app L i) (V.app L j) f Q₀ s₀ := by
  have fm := (orig.admissible _ _ _ iw jw (.inr ij) ff).1
  have blocked : noSquare ι (V.app L i) (V.app L j) f Q₀ s₀ := by
    rintro ⟨b,m,k⟩
    rw [←lift_app ι lm jw] at m
    have e : StageArrow N₀ (ι.j J) (ι.j i) (ι.j j) (ι.j f) := by
      obtain ⟨_,rfl,h⟩ := ff
      exact ⟨_,ι.ordered _ _,(ι.graph _ _ _).mpr h⟩
    apply s.blocks (actual_inclusion_original_tree ι orig lm tr) (lifted_trans ι tr)
      ((ι.mem _ _).mpr jb) (ι.natural ▸ (ι.mem _ _).mpr jw) ((ι.graph _ _ _).mpr ij) e m
    intro u p
    rw [lift_app ι lm iw] at p
    obtain ⟨x,v,rfl⟩ := (ι.members _ _).mp p
    rw [lift_app ι fm v]
    exact k x v
  have cm := s.1.2.2.1.1
  rw [lift_app ι lm iw] at cm
  exact ⟨blocked,blocked.no_reading (orig.ranks _ iw) (orig.ranks _ jw) fm cm⟩

theorem CopyPositionRank.old_sink (r : CopyPositionRank N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀)
    (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U) (root : Elementary N₀ (ι.j (V.app L V.empty)) Q₀ π₀)
    (start : V.mem V.empty B) :
    ∃ i c, V.mem i B ∧ copySink N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j B) (ι.j i) c := by
  rw [←lift_app ι lm V.laws.infinity.1.1,ι.zero] at root
  have h := actual_copy_start (actual_inclusion_original_tree ι orig lm tr) root
  obtain ⟨i,c,t,u⟩ := r.lowest h (ι.zero ▸ (ι.mem _ _).mpr start : N₀.mem N₀.empty (ι.j B))
  obtain ⟨j,v,rfl⟩ := (ι.members _ _).mp t
  exact ⟨j,c,v,u⟩


end IU13B2.Dyadic.InternalTree.Loom
