import B2DiagramGame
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



theorem chartHull.ordinalImage (h : chartHull V P A T f) (m : V.mem x A) (o : V.Ordinal x) :
    V.Ordinal (V.app f x) := by
  refine ⟨h.trans m o.1,?_,?_⟩
  · intro y t
    obtain ⟨b,u,w,rfl⟩ := h.back m t
    exact h.trans u (o.2.1 _ w)
  intro y z s' t
  obtain ⟨a,u,w,rfl⟩ := h.back m s'
  obtain ⟨b,v,r,rfl⟩ := h.back m t
  rcases o.2.2 _ _ w r with rfl|e|e
  · exact .inl rfl
  · exact .inr (.inl ((h.c.reflects u v).mpr e))
  exact .inr (.inr ((h.c.reflects v u).mpr e))

theorem framePlacement.collapsed (u : framePlacement V L I J U F P A T f) :
    fixedFrame V (V.app f L) (V.app f I) (V.app f J) (V.app f U) (V.app f F) := by
  have h := u.hull
  have e := u.tree
  refine ⟨(h.naturals u.stages u.values e.levels).1,u.diag,h.forward u.order e.forward,
    h.transitive u.order e.trans,?_,?_⟩
  · intro n w
    obtain ⟨k,r⟩ := e.pred _ w
    exact ⟨_,(h.predecessor u.order e.forward w).mpr r⟩
  intro n w
  exact (e.root _ w).imp id (h.order u.order V.laws.infinity.1.1 w).mpr


end IU13B2.Dyadic.InternalTree.Loom
