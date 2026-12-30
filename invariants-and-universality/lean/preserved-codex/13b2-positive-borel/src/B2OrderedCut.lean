import B2MarkedCut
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

def agreesBelow (V : ZFCModel.{0}) (X H κ x : V.obj) :=
  ∀ i, V.mem i X → ∀ z, V.mem z X → V.mem i κ → V.mem z κ →
    (graphIn V X H i z ↔ graphIn V X x i z)

theorem agreesBelow.form (V : ZFCModel.{0}) :
    Adm V (fun X v => agreesBelow V X (v 0) (v 1) (v 2)) := by
  have a := graphIn_adm V 0 3 4 (by decide) (by decide) (by decide)
  have b := graphIn_adm V 2 3 4 (by decide) (by decide) (by decide)
  refine (((Emb.member V 3 1).imp ((Emb.member V 4 1).imp (a.iff b))).all 4 |>.all 3).congr ?_
  intro X s
  simp (disch := decide) only [agreesBelow,Function.update_self,Function.update_of_ne]

theorem graphAt_iff (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (ax : V.mem x X) (ix : V.mem i X) (zx : V.mem z X) :
    V.atPair (V.app j x) (V.app j i) (V.app j z) ↔ V.atPair x i z := by
  have h := e.transfer3 (graphIn_adm V 0 1 2 (by decide) (by decide) (by decide)) ax ix zx
  exact (graphIn_iff ty (e.1.2 _ ax).1 (e.1.2 _ ix).1 (e.1.2 _ zx).1).symm.trans
    (h.symm.trans (graphIn_iff tx ax ix zx))

theorem pair_in_cutoff (r : levels V θ R) (o : V.Ordinal θ) (c : V.mem (supportCutoff ℓ) (V.succ θ))
    (l : V.mem i ℓ) (b : V.mem z ℓ) :
    V.mem (V.ordered i z) (V.app R (supportCutoff ℓ)) := by
  have u : V.mem (V.succ (V.succ ℓ)) (V.succ θ) := below_top (below_le o c (at_top _ _))
  have v : V.mem (V.succ ℓ) (V.succ θ) := below_top (below_le o u (at_top _ _))
  have w := r.ordinals o (below_top (below_le o v (at_top _ _)))
  have p (x y) (xx : V.mem x ℓ) (yy : V.mem y ℓ) :
      V.mem (V.pair x y) (V.app R (V.succ ℓ)) := by
    refine (r.2 _ v _).mpr ⟨ℓ,at_top _ _,?_⟩
    intro a h
    rcases (V.laws.pair_spec _ _ _).mp h with rfl|rfl
    · exact w _ xx
    exact w _ yy
  apply r.mono o c (at_top _ _)
  refine (r.2 _ u _).mpr ⟨_,at_top _ _,?_⟩
  intro y h
  rcases (V.laws.pair_spec _ _ _).mp h with rfl|rfl
  · exact p _ _ l l
  exact p _ _ l b


end IU13B2.Dyadic.InternalTree.Loom
