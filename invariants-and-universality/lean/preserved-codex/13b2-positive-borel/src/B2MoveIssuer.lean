import B2MoveRule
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

theorem issuerCode.read (h : Inaccessible V δ) (v : levels V δ W)
    (kd : V.mem κ δ) (wk : V.mem V.omega κ) (kl : V.mem κ ℓ)
    (ld : V.mem ℓ δ) (to₀ : V.Ordinal θ) (dt : V.mem δ θ)
    (ax : V.mem A (V.app W δ)) (ne : ∃ x, V.mem x A)
    (p : issuerCode V V.omega κ ℓ θ H R Y j) :
    NominalIssuer V δ W H κ ℓ θ A R Y j := by
  obtain ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,code,r,s,t,e,l,g,f,b,u,a⟩ := p
  have m := (levels_code to₀).mp code
  obtain ⟨_,p⟩ := m.1
  obtain rfl := map_at p r
  obtain rfl := map_at p s
  have w := elementary_code.mp e
  obtain rfl := map_at w.1 l
  obtain rfl := map_at w.1 g
  exact ⟨h,v,kd,wk,kl,ld,to₀,dt,m,t,w,fun x z => map_at w.1 (f x z),b,u,a,ax,ne⟩

theorem issuerCode.write (a : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (h : V.sub H (V.app W δ)) : issuerCode V V.omega κ ℓ θ H R Y j := by
  have hx : V.mem H (V.app R θ) := by
    rw [← a.r.agree a.v a.θo (below_top a.δθ) (at_top _ _)] at h
    exact (a.r.2 _ (at_top _ _) H).mpr ⟨δ,a.δθ,h⟩
  have kx := a.r.ordinals a.θo (at_top _ _) _ (a.θo.1 _ a.δθ _ a.kδ)
  have cx : V.mem (supportCutoff ℓ) δ := inaccessible_no_last_rank a.h _
    (inaccessible_no_last_rank a.h _ (inaccessible_no_last_rank a.h _ a.ellδ))
  obtain ⟨_,m⟩ := a.r.1
  refine ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,(levels_code a.θo).mpr a.r,(m.2 _ (at_top _ _)).2,
    (m.2 _ (below_top (a.θo.1 _ a.δθ _ cx))).2,a.ty,elementary_code.mpr a.el,
    (a.el.1.2 _ hx).2,(a.el.1.2 _ kx).2,?_,a.jump,a.inside,a.agree⟩
  intro x b
  have w := (a.el.1.2 _ (a.r.trans a.θo (at_top _ _) _ kx _ b)).2
  rwa [a.fixed _ b] at w


end IU13B2.Dyadic.InternalTree.Loom
