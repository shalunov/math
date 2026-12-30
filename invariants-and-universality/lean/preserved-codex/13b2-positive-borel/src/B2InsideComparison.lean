import B2InsideGround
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


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


structure innerComparison (a : localMove V δ W H κ ℓ θ R Y j A)
    (D B q T f g : V.obj) : Prop where
  ground : innerGround V A
  critical : V.mem κ A
  stock : V.mem a.K A
  classes : fixedClass a D B q
  iso : innerIso V a.T B T f
  labels : V.sub a.I B
  support : V.sub ℓ B
  fixed : ∀ s, V.mem s a.I → V.app f s = s
  low : ∀ x, V.mem x ℓ → V.app f x = x
  diag : innerEmbedding V A T g
  reads : ∀ x, V.mem x A → V.app g x = V.app f (V.app a.f x)

theorem localMove.inner (a : localMove V δ W H κ ℓ θ R Y j A)
    (h : innerGround V A) (k : V.mem κ A) :
    ∃ D B q T f g, innerComparison a D B q T f g := by
  have l := h.lists
  have ka := h.stock.stock a l k
  obtain ⟨D,B,q,c⟩ := fixedSource.quotient a
  obtain ⟨i,d⟩ := c.support ka h.gen l k
  obtain ⟨T,f,m,p,n,t,r⟩ := collapse_extensional_factor_image
    (fun _ _ x y => c.separate ka l h.distinguish x y)
  have g : innerIso V a.T B T f :=
    ⟨⟨c.values,a.after,fun _ _ => c.pairs ka l h.pairs,c.hit ka h.select⟩,m,p,n,t,r⟩
  obtain ⟨j',e,v⟩ := innerEmbedding.lifted a.step a.before g (c.holds l).1
  exact ⟨D,B,q,T,f,j',h,k,ka,c,g,i,d,c.fixedLabels ka l h.pairs i d m p t r,
    fixedCollapseInitial m p t r (ord_mem a.issuer.h.1.1 a.issuer.ellδ).1 d,e,v⟩

variable {g₀ : V.obj}
theorem innerComparison.restrict (h : innerComparison a₁ D B q T f g₀) (u : V.mem Q A) :
    ∃ k, Elementary V Q (V.app g₀ Q) k ∧ ∀ t, V.mem t Q → V.app k t = V.app g₀ t := by
  have v := h.ground
  have l := v.lists
  have r := a₁.issuer
  have o := ord_mem r.h.1.1 r.ellδ
  have ow := o.1 _ r.kell _ r.ωκ
  have t := actual_selected_omega_fixed a₁.step a₁.before a₁.after l.omega
  have w : V.app g₀ V.omega = V.omega := by rw [h.reads _ l.omega,t.1,h.low _ ow]
  apply h.diag.restrict v.rules v.tables l.omega l.internalFinite (h.diag.finite l w) _ u
  intro i p
  rw [h.reads _ (l.trans _ l.omega _ p), t.2 _ p, h.low _ (o.1 _ ow _ p)]

end IU13B2.Dyadic.InternalTree.Loom
