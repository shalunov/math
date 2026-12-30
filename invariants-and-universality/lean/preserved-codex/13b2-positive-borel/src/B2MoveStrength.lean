import B2StrongAbove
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

theorem criticalMark.restore (t : criticalMark V H β Z)
    (h : Inaccessible V δ) (v : levels V δ W) (a : V.sub H (V.app W δ))
    (k : V.mem κ δ) (w : V.mem V.omega κ)
    (s : StrongBelow V δ Z κ) : StrongBelow V δ H κ := by
  intro l kl ld θ o dt
  have co : V.mem (supportCutoff l) δ := inaccessible_no_last_rank h _
    (inaccessible_no_last_rank h _ (inaccessible_no_last_rank h _ ld))
  have kc := below_top (below_top (below_top kl))
  obtain ⟨R,Y,j,r,ty,el,zx,kx,fixed,jump,inside,agr⟩ := s _ kc co θ o dt
  have cp := below_top (o.1 _ dt _ co)
  have lp : V.mem l (supportCutoff l) := below_top (below_top (at_top _ _))
  have jo := el.map_ordinal ty kx (ord_mem h.1.1 k)
  have tx := r.trans o (at_top _ _)
  have inc := r.mono o cp lp
  rw [← r.agree v o (below_top dt) (at_top _ _)] at a
  have hx := (r.2 _ (at_top _ _) H).mpr ⟨δ,dt,a⟩
  refine ⟨R,Y,j,r,ty,el,hx,kx,fixed,jo.1 _ jump _ lp,fun x q => inside _ (inc x q),?_⟩
  intro x q
  have zero := (ord_mem h.1.1 k).1 _ w _ V.laws.infinity.1.1
  have e := r.ordinals o (below_top (o.1 _ dt _ ld)) _
    ((ord_mem h.1.1 ld).1 _ kl _ zero)
  have y := image_tagged el tx ty zx (tx _ kx _ zero) hx (fixed _ zero) t.mark _ (inside _ (inc _ q))
  exact (t.mark x).symm.trans ((agr _ (ordered_in_cutoff r o cp e q)).trans y)

theorem woodin_strong_above (w : Woodin V δ) (v : levels V δ W) (s : V.sub H (V.app W δ))
    (b : V.mem β δ) :
    ∃ κ, V.mem β κ ∧ V.mem κ δ ∧ V.Card κ ∧ V.mem V.omega κ ∧ StrongBelow V δ H κ := by
  obtain ⟨Z,m,p⟩ := criticalMark.make w.1 v s b
  obtain ⟨h,W',l,e⟩ := w
  rw [v.agree l h.1.1 (at_top _ _) (at_top _ _)] at m
  obtain ⟨κ,k,g',u,a⟩ := e _ m
  exact ⟨κ,p.above h b k u a,k,g',u,p.restore h v s k u a⟩


end IU13B2.Dyadic.InternalTree.Loom
