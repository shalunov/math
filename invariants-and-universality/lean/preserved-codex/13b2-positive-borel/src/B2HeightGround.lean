import B2HeightTruth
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

theorem settlesAt.definable (C₀ E o γ T a b p w α : Nat) :
    V.D (fun s => settlesAt V (s C₀) (s E) (s o) (s γ) (s T) (s a)
      (s b) (s p) (s w) (s α)) := by
  unfold settlesAt
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  apply ZFCModel.D.both (dChecked _ _ _ _)
  apply ZFCModel.D.both (dChecked _ _ _ _)
  let idx := heightArgs (o+2) (γ+2) (T+2) (a+2) (b+2) 1 0
  refine (dInterpret V heightLanguage (E+2) (p+2) idx).congr ?_
  intro s
  have eq : (fun i => s (idx i)) =
      heightArgs (s (o+2)) (s (γ+2)) (s (T+2)) (s (a+2)) (s (b+2)) (s 1) (s 0) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl
  rw [eq]

def rankColor (M : Presentation O) (γ T a b w D : V.obj) :=
  ∀ q, V.mem q D ↔ O.valid q ∧ ∃ α, settles M γ T a b q w α

theorem rankColor.make (M : Presentation O) (γ T a b w : V.obj) :
    ∃ D, rankColor M γ T a b w D := by
  obtain ⟨D,t⟩ := V.cut M.carrier (push M.carrier (push M.edges (push (oldLabel M V.omega)
    (push (oldLabel M γ) (push (oldLabel M T) (push a (push b (V.env w))))))))
    (fun s => ∃ α, settlesAt V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 8) α)
    (by apply ZFCModel.D.some; exact settlesAt.definable 2 3 4 5 6 7 8 1 9 0)
  exact ⟨D,fun q => (t _).trans (and_congr (M.valid _) Iff.rfl)⟩

theorem rankColor.down (h : rankColor M γ T a b w D) (k : V.mem p D)
    (l : IU11121.Forcing.Refines O q p) : V.mem q D := by
  obtain ⟨_,α,t⟩ := (h _).mp k
  exact (h _).mpr ⟨l.1,α,t.down l⟩

theorem settles.coherent [Countable V.obj] (h : settles M γ T a b p w α)
    (k : settles M γ T a b q w β) (s₁ : IU11121.Forcing.Refines O r₁ p)
    (s₂ : IU11121.Forcing.Refines O r₁ q) : α = β := by
  obtain ⟨_,g,d⟩ := generate O s₁.1
  exact (checkInclusion M g).inj _ _
    (((settles.truth M g).mpr ⟨_,d,h.down s₁⟩).unique ((settles.truth M g).mpr ⟨_,d,k.down s₂⟩))

end IU13B2.Dyadic.InternalTree.Loom
