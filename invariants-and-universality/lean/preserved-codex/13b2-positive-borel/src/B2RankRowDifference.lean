import B2CompareHeights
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

theorem height_separator (h : V.Ordinal α) (k : V.Ordinal β) (n : α ≠ β) :
    ∃ θ, V.Ordinal θ ∧ ¬ (V.mem α θ ↔ V.mem β θ) := by
  rcases ord_compare h k with s|t
  · rcases ord_compare k h with u|v
    · exact (n (V.laws.ext _ _ (fun z => ⟨u _,s _⟩))).elim
    exact ⟨_,h,fun z => not_self (z.mpr v)⟩
  exact ⟨_,k,fun z => not_self (z.mp t)⟩

theorem distinctHeights.not_same [Countable V.obj]
    (h : distinctHeights M γ T (oldLabel M V.empty) b r₁ r₂ w)
    (d : settles M γ T (oldLabel M V.empty) b q v ρ)
    (u : IU11121.Forcing.Refines O r₁ q) (z : IU11121.Forcing.Refines O r₂ q)
    (sc : ∀ n, sharpLiteralConstructible V B (rawRankRow M γ T b r₁ r₂ w n))
    (tc : ∀ n, sharpLiteralConstructible V B (rawRankRow M γ T b r₁ r₂ v n)) :
    ¬sharpSame V B (rawRankRow M γ T b r₁ r₂ w) (rawRankRow M γ T b r₁ r₂ v) := by
  obtain ⟨α,β,ne,x',y'⟩ := h
  have a₁ : settles M γ T (oldLabel M V.empty) b r₁ w α := x'
  have a₂ : settles M γ T (oldLabel M V.empty) b r₂ w β := y'
  obtain ⟨θ,o,t⟩ := height_separator (a₁.dense.ord u.1) (a₂.dense.ord z.1) ne
  obtain ⟨s₁,b₁,l⟩ := liftsRank.make M rfl sc o
  obtain ⟨s₂,b₂,_⟩ := liftsRank.make M rfl tc o
  have j := (b₁.differ sc o l u.1 z.1 a₁.true_height a₂.true_height).mpr t
  intro e
  obtain ⟨s₃,c,g₀⟩ := e.transfer rankSlot differLanguage s₁ b₁ (fun i => ⟨s₂ i,b₂ i⟩) j
  have c' : liftsRank V B (rawRankRow M γ T b r₁ r₂ v) s₃ := c
  obtain ⟨_,o',l'⟩ := c'.ordinal tc
  exact (c'.differ tc o' l' u.1 z.1 (d.down u).true_height (d.down z).true_height).mp g₀ Iff.rfl


end IU13B2.Dyadic.InternalTree.Loom
