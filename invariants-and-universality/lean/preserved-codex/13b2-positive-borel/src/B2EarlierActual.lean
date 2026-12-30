import B2EarlierIncoming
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


theorem earlierDirectory.attempts (u : earlierDirectory V δ W F ℓ θ A D)
    (z : earlierGraphs V A X P)
    (w : V.isTrans X) (x : V.mem D X) (s : V.sub X U)
    (h : Inaccessible V ν) (v : levels V ν H) (r : U = V.app H ν)
    (aq : V.mem Q A) (q : V.mem Q U) (a : Inaccessible V η)
    (l : levels V η L) (y : Q = V.app L η) (p : V.mem ℓ η) :
    ∀ k, V.mem k F → earlierAttempt V U V.omega Q k ℓ P := by
  have big : V.isTrans U := r.symm ▸ v.trans h.1.1 (at_top _ _)
  have tq : V.isTrans Q := y.symm ▸ l.trans a.1.1 (at_top _ _)
  have range : V.mem ℓ Q := y.symm ▸ l.ordinals a.1.1 (at_top _ _) _ p
  intro k m
  obtain ⟨R,Y,j,b,be⟩ := u k m
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y w
  have t := split (split (split (split (w _ x _ be)).2).2).2
  have d : V.mem b.T X := t.1
  have f : V.mem b.f X := (split t.2).1
  obtain ⟨c,g⟩ := b.slice aq tq ⟨_,range⟩
  have y₀ : V.mem c.T U := g.target.symm ▸ big _ (s _ d) _ (b.step.1.2 _ aq).1
  have low := c.subtreeLow a l y p
  have cl := low.realize l a y
  have vals := big _ q
  have cf : V.mem c.f U := by
    have d' := rank_map_mem h v (r ▸ q) (r ▸ y₀) c.step.1
    exact r.symm ▸ d'
  have sm := cl.small v h (r ▸ q) low.labels (r ▸ y₀)
  rw [← r] at sm
  have kk : V.mem k η := a.1.1.1 _ p _ c.issuer.kell
  have small : seedClosed V k Q := y.symm ▸ seedClosed.rank a l kk
  exact ⟨b.T,b.f,(z _ _).mpr ⟨d,f,b.after,b.step⟩,_,y₀,_,cf,g.contract low,
    _,vals _ low.labels,_,vals _ low.tuples,_,vals _ low.src,_,vals _ low.dst,
    _,vals _ low.unary,_,vals _ low.binary,_,sm.1,_,sm.2,low.stock a l y,cl,
    (subtreeRead.iff c.step.1).mpr (c.issue.literalSpan c.before c.after c.step.1 small).2.2.1⟩

end IU13B2.Dyadic.InternalTree.Loom
