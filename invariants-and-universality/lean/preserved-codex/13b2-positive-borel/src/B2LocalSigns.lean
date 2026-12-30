import B2PacketBridges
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

variable {P' I' : a'.ext.obj}

def localChallenge (a : actualAlphabet V δ) (d R : V.obj) (P I : a.ext.obj)
    (γ T : V.obj) (x y : a.ext.obj) :=
  ∃ K H L, finiteChallenge a.ext (a.emb.j γ) (sectionLevels a.ext (a.emb.j T) x y)
    (a.emb.j R) a.F P I (a.emb.j d) K H L

structure localSigns (a : actualAlphabet V δ) (d R : V.obj) (P I : a.ext.obj)
    (N γ T U : V.obj) : Prop where
  accepted : ∀ x y, a.ext.mem x (C a.ext) → a.ext.mem y (C a.ext) →
    (localChallenge a d R P I γ U x y ↔ ordinalProjection a.ext (a.emb.j γ) (a.emb.j T) x y)
  refused : ∀ x y, a.ext.mem x (C a.ext) → a.ext.mem y (C a.ext) →
    (localChallenge a d R P I γ T x y ↔ ordinalProjection a.ext (a.emb.j γ) (a.emb.j U) x y)
  exclusive : ∀ x y, a.ext.mem x (C a.ext) → a.ext.mem y (C a.ext) →
    (localChallenge a d R P I γ T x y ↔ ¬localChallenge a d R P I γ U x y)
  old : ∀ x y, V.mem x (C V) → V.mem y (C V) →
    (localChallenge a d R P I γ U (a.emb.j x) (a.emb.j y) ↔ V.atPair N x y) ∧
    (localChallenge a d R P I γ T (a.emb.j x) (a.emb.j y) ↔ ¬V.atPair N x y)

theorem issuerRun.local_signs (r : issuerRun a' d R P' I')
    (m : moveSystem a' H κ θ d R) (p : projectionWitness (levyPresentation V δ) N γ T U) :
    localSigns a' d R P' I' N γ T U := by
  obtain ⟨e,l⟩ := p.2 a'.gen
  constructor
  · intro x y a b
    exact (r.challenge_iff m (l x y).2).trans
      ⟨(e.covers x y a b).resolve_right,e.disjoint x y a b⟩
  · intro x y a b
    exact (r.challenge_iff m (l x y).1).trans
      ⟨(e.covers x y a b).resolve_left,fun t z => e.disjoint x y a b z t⟩
  · intro x y a b
    exact (r.challenge_iff m (l x y).1).trans (not_congr <|
      ((r.challenge_iff m (l x y).2).trans
        ⟨(e.covers x y a b).resolve_right,e.disjoint x y a b⟩).symm)
  intro x y a b
  have t := l (a'.emb.j x) (a'.emb.j y)
  refine ⟨(r.challenge_iff m t.2).trans ?_,(r.challenge_iff m t.1).trans ?_⟩
  · exact (not_congr ((ordinalProjection.absolute a'.emb a b).trans
      (e.negative x y a b))).trans not_not
  exact not_congr ((ordinalProjection.absolute a'.emb a b).trans (e.positive x y a b))

end IU13B2.Dyadic.InternalTree.Loom
