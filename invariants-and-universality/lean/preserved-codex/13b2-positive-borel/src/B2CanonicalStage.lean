import B2OldComparisons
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

structure comparedBase (V : ZFCModel.{0}) (δ W H κ A x : V.obj) : Prop where
  stage : A = V.app W (V.succ (supportCutoff κ))
  small : V.mem A (V.app W δ)
  trans : V.isTrans A
  critical : V.mem κ A
  test : V.mem x A
  trace : ∀ z, V.mem z x ↔ V.mem z H ∧ V.mem z (V.app W (supportCutoff κ))
  bits : ∀ i, V.mem i κ → (V.mem i H ↔ V.mem i x)
  comparisons : ∀ i z, V.mem i κ → V.mem z κ → (V.atPair H i z ↔ V.atPair x i z)

theorem comparedBase.exists (v : levels V δ W) (r : Inaccessible V δ) (k : V.mem κ δ) (H : V.obj) :
    ∃ A x, comparedBase V δ W H κ A x := by
  have p := inaccessible_no_last_rank r
  have b : V.mem (supportCutoff κ) δ := p _ (p _ (p _ k))
  have w := p _ b
  have a := below_top w
  have c := below_top b
  obtain ⟨x,s⟩ := V.cut H (V.env (V.app W (supportCutoff κ))) (fun s => V.mem (s 0) (s 1))
    (by sets16410)
  change ∀ z, V.mem z x ↔ V.mem z H ∧ V.mem z (V.app W (supportCutoff κ)) at s
  have xx := (v.2 _ a x).mpr ⟨supportCutoff κ,at_top _ _,fun _ l => ((s _).mp l).2⟩
  have l : V.mem κ (V.succ (supportCutoff κ)) := below_top (below_top (below_top (at_top _ _)))
  have u := v.ordinals r.1.1 a _ l
  have sm := (v.2 _ (at_top _ _) (V.app W (V.succ (supportCutoff κ)))).mpr
    ⟨_,w,fun _ h => h⟩
  refine ⟨_,x,rfl,sm,v.trans r.1.1 a,u,xx,s,?_,?_⟩
  · intro i z
    exact ((s _).trans (and_iff_left (v.ordinals r.1.1 c _ (below_top (below_top (below_top z)))))).symm
  intro i z e f'
  exact ((s _).trans (and_iff_left (pair_in_cutoff v r.1.1 c e f'))).symm


end IU13B2.Dyadic.InternalTree.Loom
