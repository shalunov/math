import B2TicketRank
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

variable {C : V.obj} {𝓖 : SharpTruthFrame V U B}

structure patched (V : ZFCModel.{0}) (e i C b a u : V.obj) : Prop where
  old : ∀ x, V.mem x C → ∀ t y, sharpTagAt V u t x y ↔ sharpTagAt V e t x y
  test : ∀ t y, sharpTagAt V u t b y ↔ t = sharpTag V 2 ∧ y = a ∨ t = sharpTag V 3 ∧ y = V.empty
  step : ∀ t y, sharpTagAt V u t (V.succ b) y ↔ t = sharpTag V 5 ∧ y = b ∨ t = sharpTag V 6 ∧ y = i
  univ : ∀ t y, sharpTagAt V u t (V.succ (V.succ b)) y ↔ t = sharpTag V 7 ∧ y = i
  pad : ∀ x, ¬V.mem x C → x ≠ b → x ≠ V.succ b → x ≠ V.succ (V.succ b) →
    ∀ t y, ¬sharpTagAt V u t x y

theorem patched.make (h : rootedAt V e i C b)
    (f : ∀ t x y, sharpTagAt V u t x y ↔ patchAt V e C b i a t x y) :
    patched V e i C b a u := by
  obtain ⟨n₁,n₂⟩ := succ_ne_self' V b
  have n₃ := (succ_ne_self' V (V.succ b)).1
  have v₁ : ¬V.mem b C := fun x => (h.fresh x).1 rfl
  have v₂ : ¬V.mem (V.succ b) C := fun x => (h.fresh x).2.1 rfl
  have v₃ : ¬V.mem (V.succ (V.succ b)) C := fun x => (h.fresh x).2.2 rfl
  constructor
  · intro x j t y
    obtain ⟨x₁,x₂,x₃⟩ := h.fresh j
    simp [f,patchAt,patchTags,j,x₁,x₂,x₃]
  · intro t y
    simp [f,patchAt,patchTags,v₁,n₁.symm,n₂.symm]
  · intro t y
    simp [f,patchAt,patchTags,v₂,n₁,n₃.symm]
  · intro t y
    simp [f,patchAt,patchTags,v₃,n₂,n₃]
  intro x j s t l g z
  simp [f,patchAt,patchTags,j,s,t,l]

theorem patch_pair_mask (V : ZFCModel.{0}) :
    V.mem (V.pair (sharpTag V 5) (sharpTag V 6)) (sharpLiteralMasks V) ∧
    V.mem (V.pair (sharpTag V 7) (sharpTag V 7)) (sharpLiteralMasks V) := by
  constructor
  all_goals
    unfold sharpLiteralMasks
    refine (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
      ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,?_⟩
  · exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  exact (V.laws.pair_spec _ _ _).mpr (.inr rfl)


end IU13B2.Dyadic.InternalTree.Loom
