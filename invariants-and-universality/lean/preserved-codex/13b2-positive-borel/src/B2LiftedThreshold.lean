import B2TwoForcingRows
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

def rankNames {D : Type} (t : Nat → D) (k : Nat) := t (k+4)

theorem liftsRank.names (h : liftsRank V B (rawRankRow M γ T b r₁ r₂ w) t)
    (sc : ∀ n, sharpLiteralConstructible V B (rawRankRow M γ T b r₁ r₂ w n))
    (l : properLabel V B M.carrier θ (t 13) true) :
    namedThreshold M B γ T (oldLabel M V.empty) b θ w (rankNames t) := by
  refine ⟨fun k => (h (k+4)).1,?_⟩
  intro S g
  have eval (i : Nat) (k : i ≠ 13) (q : readMode i = true) :
      g.name (t i) = IU11121.Extension.check M g (rawRankRow M γ T b r₁ r₂ w i) :=
    properLabel.val (M := M) g (h.check sc _ k q)
  have out : g.name (t 13) = IU11121.Extension.check M g θ := properLabel.val (M := M) g l
  have name : t 11 = b := h.fixed sc 11 (by decide) rfl
  rw [oldLabel.value M g V.empty]
  funext k
  rcases k with _|_|_|_|_|_|_|_|_|_|k
  · exact eval 4 (by decide) rfl
  · exact eval 5 (by decide) rfl
  · exact eval 6 (by decide) rfl
  · exact eval 7 (by decide) rfl
  · exact eval 8 (by decide) rfl
  · exact eval 9 (by decide) rfl
  · exact eval 10 (by decide) rfl
  · exact congrArg g.name name
  · exact eval 12 (by decide) rfl
  · exact out
  exact eval (k+14) (by omega) (by unfold readMode; exact decide_eq_true (by omega))

def rankReindex (k : Nat) := push k (push 1 (push 2 (fun n => n+4)))

theorem liftsRank.reindex (h : liftsRank V B (rawRankRow M γ T b r₁ r₂ w) t)
    (sc : ∀ n, sharpLiteralConstructible V B (rawRankRow M γ T b r₁ r₂ w n))
    (k : Nat) (p : t k = q) :
    t ∘ rankReindex k = sharpForceFrame M q (rankNames t) := by
  funext n
  rcases n with _|_|_|n
  · exact p
  · exact h.fixed sc 1 (by decide) rfl
  · exact h.fixed sc 2 (by decide) rfl
  rfl


end IU13B2.Dyadic.InternalTree.Loom
