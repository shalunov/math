import B2LiftedThreshold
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

def rankTest (i : Nat) :=
  sharpRename (rankReindex i) (sharpForceSyntax (sharpFNot (sharpFNot thresholdLanguage)))

def differLanguage := sharpFNot (sharpFIff (rankTest 0) (rankTest 3))

theorem liftsRank.read (h : liftsRank V B (rawRankRow M γ T b r₁ r₂ w) t)
    (sc : ∀ n, sharpLiteralConstructible V B (rawRankRow M γ T b r₁ r₂ w n))
    (o : V.Ordinal θ) (l : properLabel V B M.carrier θ (t 13) true)
    (k : Nat) (p : t k = q) (v : O.valid q)
    (d : trueHeight M γ T (oldLabel M V.empty) b q w α) [Countable V.obj] :
    sharpSat V B t (rankTest k) ↔ V.mem α θ := by
  have pc : sharpLiteralConstructible V B M.carrier := sc 1
  have lc : sharpLiteralConstructible V B M.edges := sc 2
  refine (sharp_class_rename _ _ _ _ _).trans ?_
  rw [h.reindex sc k p]
  exact (h.names sc l).all pc lc o d v

theorem liftsRank.differ [Countable V.obj]
    (h : liftsRank V B (rawRankRow M γ T b r₁ r₂ w) t)
    (sc : ∀ n, sharpLiteralConstructible V B (rawRankRow M γ T b r₁ r₂ w n))
    (o : V.Ordinal θ) (l : properLabel V B M.carrier θ (t 13) true)
    (u : O.valid r₁) (v : O.valid r₂)
    (d : trueHeight M γ T (oldLabel M V.empty) b r₁ w α)
    (e : trueHeight M γ T (oldLabel M V.empty) b r₂ w β) :
    sharpSat V B t differLanguage ↔ ¬(V.mem α θ ↔ V.mem β θ) := by
  have i : t 0 = r₁ := h.fixed sc 0 (by decide) rfl
  have j : t 3 = r₂ := h.fixed sc 3 (by decide) rfl
  have x' := h.read sc o l _ i u d
  have y' := h.read sc o l _ j v e
  change (¬ sharpSat V B t (sharpFIff (rankTest 0) (rankTest 3))) ↔ _
  unfold sharpFIff
  rw [sharp_sat_and]
  exact not_congr ((show ((sharpSat V B t (rankTest 0) → sharpSat V B t (rankTest 3)) ∧
      (sharpSat V B t (rankTest 3) → sharpSat V B t (rankTest 0))) ↔ _ from
      ⟨fun z => ⟨z.1,z.2⟩,fun z => ⟨z.mp,z.mpr⟩⟩).trans (iff_congr x' y'))


end IU13B2.Dyadic.InternalTree.Loom
