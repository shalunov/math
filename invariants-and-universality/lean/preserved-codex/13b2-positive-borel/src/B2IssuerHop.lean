import B2IssuerClock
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

variable {a' : actualAlphabet V δ}

variable {P' I' : a'.ext.obj}

open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {O' C' S' : V.obj}

def nextTest (V : ZFCModel.{0}) (G Q u v : V.obj) :=
  ∃ n i A x m h B y e β ℓ κ f Z₀ Z₁ E₁ E₂,
    clockAt V n i A x u ∧ clockAt V m h B y v ∧ m = V.succ n ∧ V.mem i h ∧
    V.atPair Q n β ∧ V.atPair G h e ∧ recordAt V A B f κ ℓ Z₀ Z₁ E₁ E₂ e ∧
    V.mem β ℓ ∧ V.atPair f x y

theorem nextTest.internal (V : ZFCModel.{0}) (X G Q : V.obj) :
    ∃ r, V.Rel X X r (nextTest V G Q) := by
  exact V.relate X X (push G (V.env Q))
    (fun s => nextTest V (s 2) (s 3) (s 0) (s 1))
    (by
      unfold nextTest
      repeat first | apply clockAt.definable | apply recordAt.definable |
        apply ZFCModel.D.both | apply ZFCModel.D.atom | apply ZFCModel.D.atPair |
        apply ZFCModel.D.succEq | apply ZFCModel.D.some)

theorem issuedRecord.lift (ι : Inclusion V N₀) (m : localMove V δ W H κ ℓ θ R Y j A) :
    ι.j m.issue.record = edgeRecord N₀ (ι.j A) (ι.j m.T) (ι.j m.f) (ι.j κ) (ι.j ℓ)
      (ι.j m.I) (ι.j m.K) (ι.j m.E₁) (ι.j m.E₂) := by
  change ι.j (edgeRecord V A m.T m.f κ ℓ m.I m.K m.E₁ m.E₂) = _
  simp only [edgeRecord,ι.ordered]

theorem edgeRecord.extract {l' I' K' E₁' E₂' : V.obj}
    (r : edgeRecord V A T f κ ℓ I K E₁ E₂ = edgeRecord V B U F k l' I' K' E₁' E₂') :
    ℓ = l' ∧ A = B ∧ T = U ∧ f = F := by
  obtain ⟨e,p⟩ := ordered_inj (M := V) r
  obtain ⟨_,q⟩ := ordered_inj (M := V) p
  obtain ⟨a,v⟩ := ordered_inj (M := V) q
  obtain ⟨b,w⟩ := ordered_inj (M := V) v
  exact ⟨e,a,b,(ordered_inj (M := V) w).1⟩


end IU13B2.Dyadic.InternalTree.Loom
