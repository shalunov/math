import B2SemanticFork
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

def rankRegion (M : Presentation O) (γ T a b r s A D : V.obj) :=
  ∀ w, V.mem w D ↔ V.mem w A ∧ separatesRanks M γ T a b r s w

theorem rankRegion.make [Countable V.obj] (M : Presentation O) (γ T a b r s A : V.obj) :
    ∃ D, rankRegion M γ T a b r s A D := by
  obtain ⟨D,d⟩ := V.cut A
    (push M.carrier (push M.edges (push (oldLabel M V.omega) (push (oldLabel M γ)
      (push (oldLabel M T) (push a (push b (push r (V.env s)))))))))
    (fun t => ∃ α β, α ≠ β ∧
      denseHeightAt V (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 0) α ∧
      denseHeightAt V (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 9) (t 0) β)
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.both
      · sets16410
      apply ZFCModel.D.both
      · exact denseHeightAt.definable 3 4 5 6 7 8 9 10 2 1
      exact denseHeightAt.definable 3 4 5 6 7 8 9 11 2 0)
  exact ⟨D,fun w => (d w).trans (and_congr Iff.rfl separatesRanks.dense_iff.symm)⟩

theorem rankRegion.unique (s : rankRegion M γ T a b r₁ r₂ A D)
    (t : rankRegion M γ T a b r₁ r₂ A F) : D = F :=
  V.laws.ext _ _ (fun x => (s x).trans (t x).symm)


end IU13B2.Dyadic.InternalTree.Loom
