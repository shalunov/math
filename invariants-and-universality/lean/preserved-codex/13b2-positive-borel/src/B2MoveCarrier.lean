import B2MoveTables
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

variable {V₀ E₁ E₂ o c' : V.obj}

def readStock (V : ZFCModel.{0}) (o κ ℓ I K Z V₀ : V.obj) :=
  (∀ s, V.mem s I ↔ (∃ n, V.mem n o ∧ LevyGraph V s n ℓ) ∧ DistinctSeedCoordinates V s) ∧
  (∀ z, V.mem z K ↔ ∃ n, V.mem n o ∧ V.Map z n κ) ∧
  V.Product K K Z ∧ V.Product I I V₀

theorem readStock.definable (V : ZFCModel.{0}) (o k l i a z v : Nat) :
    V.D (fun s => readStock V (s o) (s k) (s l) (s i) (s a) (s z) (s v)) := by
  unfold readStock LevyGraph DistinctSeedCoordinates Sets.Product
  sets16410

def readCarrier (V : ZFCModel.{0}) (K A G E₁ I W₀ : V.obj) :=
  (∀ g, V.mem g G ↔ ∃ C, PartialFunctionOn V K A g C) ∧
    ∀ w, V.mem w W₀ ↔ ShortRepresentative V K A G E₁ I w

theorem readCarrier.definable (V : ZFCModel.{0}) (k a g e i w : Nat) :
    V.D (fun s => readCarrier V (s k) (s a) (s g) (s e) (s i) (s w)) := by
  unfold readCarrier ShortRepresentative PartialFunctionOn LevyGraph
  sets16410

def readQuotient (V : ZFCModel.{0}) (K A I E₂ W₀ q T f : V.obj) :=
  V.Map q W₀ T ∧ (∀ y, V.mem y T → ∃ w, V.mem w W₀ ∧ V.atPair q w y) ∧
  (∀ w z x y, V.mem w W₀ → V.mem z W₀ → V.atPair q w x → V.atPair q z y →
    (ShortExtenderRead V E₂ w z false ↔ V.mem x y)) ∧
  (∀ x y, V.atPair f x y → ∃ s g t, V.mem s I ∧ SeedConstant V K A g x ∧
    t = V.ordered g s ∧ V.atPair q t y)

theorem readQuotient.definable (V : ZFCModel.{0}) (k a i e w q t f : Nat) :
    V.D (fun s => readQuotient V (s k) (s a) (s i) (s e) (s w) (s q) (s t) (s f)) := by
  unfold readQuotient ShortExtenderRead ShortBinaryTest testAt SeedConstant LevyGraph
  simp only [Bool.false_eq_true,ite_false]
  sets16410


end IU13B2.Dyadic.InternalTree.Loom
