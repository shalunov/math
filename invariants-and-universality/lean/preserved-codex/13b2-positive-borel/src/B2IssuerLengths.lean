import B2IssuerCommute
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

variable (h : issuerNeighbors V L I J B D P T Z)
    (orig : OriginalTreeDiagram V L I J F)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U)

include h fw in
theorem issuerNeighbors.increasing (vb : V.mem v B) (ib : V.mem i B)
    (vi : TreeStep V I v i) : V.sub (V.app D v) (V.app D i) := by
  intro x xn
  suffices o : TreeStep V I v i → ∃ d, V.atPair D i d ∧ V.mem x d by
    obtain ⟨_,d,k⟩ := o vi
    rwa [map_at h.lengths d]
  refine issuerNeighbors.induct fw (s := push v (push I (push D (V.env x))))
    (C := fun s => TreeStep V (s 2) (s 1) (s 0) →
      ∃ d, V.atPair (s 3) (s 0) d ∧ V.mem (s 4) d) (by unfold TreeStep; sets16410) i ib ?_
  intro j jb prev vj
  refine ⟨_,(h.lengths.2 _ jb).2,?_⟩
  change TreeStep V I v j at vj
  rcases vj with rfl|lt
  · exact xn
  have j₀ : j ≠ V.empty := fun e => V.laws.empty_spec _ (e ▸ fw _ _ lt)
  obtain ⟨k,u,a,ar,_,imm,_⟩ := h.pred _ jb j₀
  obtain ⟨d,q,p⟩ := prev _ ar.fromStage ar.advances (imm _ vb lt)
  change V.mem x (V.app D j)
  rw [ar.length]
  apply (ord_mem a.issuer.h.1.1 a.issuer.ellδ).1 _ a.issuer.kell
  apply ar.left
  change V.atPair D k d at q
  rw [map_at h.lengths q]
  exact p

include h orig fw in
theorem issuerNeighbors.support (vb : V.mem v B) (ib : V.mem i B)
    (vi : TreeStep V I v i) (g : StageArrow V J v i f) :
    ∀ x, V.mem x (V.app D v) → V.app f x = x := by
  intro x m
  obtain ⟨_,_,a,u⟩ := h.next _ vb
  obtain ⟨_,_,b,w⟩ := h.next _ ib
  have xv := u.critical _ (u.left _ m)
  have xi := w.left _ (h.increasing fw vb ib vi _ m)
  have fx := ((orig.admissible _ _ _ (h.times _ vb) (h.times _ ib) vi g).1.2 _ xv).1
  have z := h.commutes orig fw vb ib vi g xv
  rw [w.label,u.label,a.issuer.fixed _ (u.left _ m)] at z
  have tr := b.issuer.r.trans b.issuer.θo (at_top _ _) _ (issuer_below b.issuer _ b.issuer.ax)
  exact b.issuer.el.2.1 _ _ (tr _ fx) (tr _ (w.critical _ xi)) (z.trans (b.issuer.fixed _ xi).symm)


end IU13B2.Dyadic.InternalTree.Loom
