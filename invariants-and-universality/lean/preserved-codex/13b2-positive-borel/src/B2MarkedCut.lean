import B2IssuedJump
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

theorem issuer_bounded (w : NominalIssuer V δ W H κ ℓ θ A R Y j) (s : V.sub H (V.app W δ)) :
    V.mem H (V.app R θ) ∧ V.mem κ (V.app R θ) ∧ V.sub ℓ (V.app j κ) ∧
      V.mem (supportCutoff ℓ) (V.succ θ) := by
  have l := issuer_below w
  have kx := l _ (w.v.ordinals w.h.1.1 (at_top _ _) _ w.kδ)
  have jo := w.el.map_ordinal w.ty kx (ord_mem w.h.1.1 w.kδ)
  have p : V.mem ℓ (supportCutoff ℓ) := below_top (below_top (at_top _ _))
  have cx := inaccessible_no_last_rank w.h _ (inaccessible_no_last_rank w.h _
    (inaccessible_no_last_rank w.h _ w.ellδ))
  rw [← w.r.agree w.v w.θo (below_top w.δθ) (at_top _ _)] at s
  exact ⟨(w.r.2 _ (at_top _ _) H).mpr ⟨δ,w.δθ,s⟩,kx,jo.1 _ (jo.1 _ w.jump _ p),
    below_top (w.θo.1 _ w.δθ _ cx)⟩

theorem localMove.accepts (m : localMove V δ W H κ ℓ θ R Y j A)
    (s : V.sub H (V.app W δ)) (k : V.mem κ A) (a : V.mem x A)
    (read : ∀ i, V.mem i κ → (V.mem i H ↔ V.mem i x)) :
    ∀ i, V.mem i ℓ → (V.mem i H ↔ V.mem i (V.app m.f x)) := by
  have w := m.issuer
  obtain ⟨hx,kx,l,c⟩ := issuer_bounded w s
  have xx := issuer_below w _ (w.v.trans w.h.1.1 (at_top _ _) _ w.ax _ a)
  have transfer := w.el.transfer3 (((Emb.member V 3 1).imp
    ((Emb.member V 3 0).iff (Emb.member V 3 2))).all 3) hx kx xx
  have y : ∀ i, V.mem i Y → V.mem i (V.app j κ) →
      (V.mem i (V.app j H) ↔ V.mem i (V.app j x)) := transfer.mp (fun i _ => read i)
  intro i p
  have u := w.r.ordinals w.θo c _ (below_top (below_top (below_top p)))
  exact (w.agree i u).trans ((y i (w.inside _ u) (l _ p)).trans
    ((m.jumps k).2.2.2 _ a _ p).symm)


end IU13B2.Dyadic.InternalTree.Loom
