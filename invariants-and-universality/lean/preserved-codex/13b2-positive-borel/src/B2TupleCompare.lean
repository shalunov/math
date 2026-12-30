import B2TupleSlots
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

def atRanges (V : ZFCModel.{0}) (U B m z : V.obj) (s : Nat → V.obj) (φ : Formula) :=
  ∀ Y, V.mem Y U → (∀ j, V.mem j m → V.mem (V.app z j) Y) → sharpSat V B (push Y s) φ

theorem syntaxFor.ranges (syn : syntaxFor 𝓖 P) (m₀ : V.Map A V.omega V.omega)
    (mw : V.mem m V.omega)
    (elem : classElementary V.mem (fun x => V.mem x U) (sharpLiteralConstructible V B))
    (φ : Formula) :
    ∃ l, V.mem l 𝓖.C ∧ ∀ x z, V.mem x 𝓖.E →
       (∀ j, V.mem j m → V.app x (V.app A j) = V.app z j) →
       (V.atPair 𝓖.S l x ↔ atRanges V U B m z (sharpExternalEnv V x) φ) := by
  obtain ⟨c,v,a⟩ := sharp_ordinary_tarski 𝓖 syn 0 φ
  obtain ⟨D,d,u⟩ := shiftIndex m₀
  obtain ⟨l,k,q⟩ := syn.guardedAll v d mw
  refine ⟨l,k,?_⟩
  intro x z xe r
  rw [q x xe]
  have tr Y f (fe : V.mem f 𝓖.E) (g : sharpAssignmentPush V x f Y) :
      V.atPair 𝓖.S c f ↔ sharpSat V B (push Y (sharpExternalEnv V x)) φ := by
    have b := elem.2 (sharpExternalEnv V f)
      (fun n => ((𝓖.env _ fe).2 _ (sharp_tag_natural V n)).1) φ
    have j := (a _ fe).trans b
    rwa [sharp_external_env_push V (𝓖.env _ xe) (𝓖.env _ fe) g] at j
  constructor
  · intro h Y g hit
    obtain ⟨f,fe,p⟩ := 𝓖.closure _ _ xe g
    exact (tr Y f fe p).mp (h _ _ g fe p
      ((readsSet.reads mw (𝓖.env _ xe) m₀ d u r p (𝓖.env _ fe)).mpr hit))
  intro h Y f g fe p sd
  exact (tr Y f fe p).mpr (h _ g
    ((readsSet.reads mw (𝓖.env _ xe) m₀ d u r p (𝓖.env _ fe)).mp sd))

theorem atRanges.prefix (φ : Formula)
    (e : ∀ i, i < sharpFreeBound φ → s i = t i) :
    atRanges V U B m z s φ ↔ atRanges V U B m z t φ := by
  have g (Y : V.obj) : sharpSat V B (push Y s) φ ↔ sharpSat V B (push Y t) φ := by
    apply sharp_finite_free_vars
    intro n l
    cases n with
    | zero => rfl
    | succ n => exact e n (Nat.lt_of_succ_lt l)
  exact ⟨fun h Y a b => (g Y).mp (h Y a b),fun h Y a b => (g Y).mpr (h Y a b)⟩


end IU13B2.Dyadic.InternalTree.Loom
