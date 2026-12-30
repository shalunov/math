import B2TrackedGame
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

variable {a' : actualAlphabet V δ} {G' D' T' U' γ' : N₀.obj}

theorem blockedPair.iff_failure [Countable V.obj] {φ ψ : Formula}
    (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    (h : allLiteralTails V) (t : allLiteralTails (extension M g))
    (δ : (extension M g).obj) :
    blockedPair M g δ ↔ ¬closedBT (extension M g) := by
  let E := extension M g
  have : Countable E.obj := extension_countable M g
  constructor
  · rintro ⟨X,_,_,_,_,_,a,e,u,no,_⟩ s
    exact no (s X a e u)
  intro r
  by_contra n
  apply r
  intro X a e u
  by_contra no
  obtain ⟨π,d⟩ := grid_exists E
  have p := closedTests.project sys hc M g u e
  obtain ⟨f,k,R,N,q⟩ := finalPair.obtain_pair M g h d p
  apply n
  refine ⟨X,π,f,k,R,N,a,e,u,no,p,d,q,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q₀⟩ := q
  exact originalSign.pair t δ d e u p q₀.1 fun w =>
    no (q₀.graph d (dyadic_agreement sys hc M g) a e u w)

def actualOutcome (M : Presentation O) (g : Generic O S) (δ : (extension M g).obj) :=
  let E := extension M g
  pairedResult E ∨ (¬pairedResult E ∧ blockedPair M g δ ∧
    (silverHolds E (silverEvery sharpEMTheta) → crossLoss M g δ))

theorem actual_outcome [Countable V.obj] {φ ψ : Formula}
    (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    (h : allLiteralTails V) (t : allLiteralTails (extension M g))
    (δ : (extension M g).obj) : actualOutcome M g δ := by
  by_cases j : pairedResult (extension M g)
  · exact .inl j
  refine .inr ⟨j,(blockedPair.iff_failure sys hc M g h t δ).mpr ?_,
    fun a => (crossed_alternative sys hc M g h a δ).resolve_left j⟩
  exact fun u => j ⟨u.in_one_model,u.printedTests⟩

end IU13B2.Dyadic.InternalTree.Loom
