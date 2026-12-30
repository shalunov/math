import B2WordPair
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

variable {ℛ₀ : V.obj → V.obj → Prop} {l l' : Nat}

theorem adjoinGuard.defines (a₀ : sharpLiteralConstructible V B a)
    (b₀ : sharpLiteralConstructible V B b) :
    markedDefines V B (push a (V.env b)) adjoinGuard.compile (V.adjoin a b) := by
  refine ⟨sharp_marked_union (sharp_marked_pair a₀ (sharp_marked_pair b₀ b₀)),?_⟩
  intro y q
  exact (sharp_sat_bounded _ _ (rowIn.push q (rowIn.push a₀ (s := V.env b)
    (fun _ => b₀)))).trans (adjoinGuard.sat _)

theorem movesAt.reads (u : fixedAt V B ℛ₀ 11 T) (v : movesAt V B ℛ₀ 7 w y) :
    movesAt V B ℛ₀ 18 (readBank V T w) (readBank V T y) := by
  have b : fixedAt V B ℛ₀ 17 (entryBank V T) := u.twice.twice.twice
  have q := v.grow (by decide : 7 ≤ 17)
  exact movesAt.result (b.moves.cons (s := V.env w) (t := V.env y) (fun _ => q))
    (adjoinGuard.defines b.1 v.1) (adjoinGuard.defines b.1 v.2.1)

theorem rootConstants.rows (h : rootConstants M π J I K L b f r₁ r₂ B ℛ₀)
    (g : fixedAt V B ℛ₀ 1 γ) (l : fixedAt V B ℛ₀ 11 T)
    (o : fixedAt V B ℛ₀ 0 V.omega) (e : fixedAt V B ℛ₀ 0 V.empty)
    (d : movesAt V B ℛ₀ 7 w y) (a : MarkAgreement V B ℛ₀) :
    sharpSame V B (rawRankRow M γ T b r₁ r₂ w) (rawRankRow M γ T b r₁ r₂ y) := by
  have q : ∀ j, movesAt V B ℛ₀ 18 (rawRankRow M γ T b r₁ r₂ w j)
      (rawRankRow M γ T b r₁ r₂ y j) :=
    (h.left.grow (by decide : _ ≤ 18)).moves.cons (
    (h.poset.grow (by decide : _ ≤ 18)).moves.cons (
    (h.edges.grow (by decide : _ ≤ 18)).moves.cons (
    (h.right.grow (by decide : _ ≤ 18)).moves.cons (
    (o.grow (by decide : _ ≤ 18)).moves.cons (
    (g.grow (by decide : _ ≤ 18)).moves.cons (
    (l.grow (by decide : _ ≤ 18)).moves.cons (
    (l.twice.grow (by decide : _ ≤ 18)).moves.cons (
    (l.twice.twice.grow (by decide : _ ≤ 18)).moves.cons (
    (l.twice.twice.twice.grow (by decide : _ ≤ 18)).moves.cons (
    (e.grow (by decide : _ ≤ 18)).moves.cons (
    (h.name.grow (by decide : _ ≤ 18)).moves.cons (
    (d.reads l).cons (
    (e.grow (by decide : _ ≤ 18)).moves.cons (fun _ => d.grow (by decide)))))))))))))))
  exact a.step 18 _ _ (fun n => (q n).2.2)


end IU13B2.Dyadic.InternalTree.Loom
