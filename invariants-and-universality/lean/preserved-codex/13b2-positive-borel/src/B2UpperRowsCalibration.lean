import B2UpperRowsLifted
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


theorem localMove.calibration (r : localMove V δ W H κ ℓ θ R Y j A)
    (h : Inaccessible V σ) (v : levels V σ H') (e : A = V.app H' σ) (l : V.mem ℓ σ) :
    lowCopy V A r.T r.f κ ℓ r.I r.K r.Z r.V₀ r.E₁ r.E₂ r.W₀ r.q := by
  subst A
  have c := r.ownedCarrier h v rfl l
  have y := r.subtreeLow h v rfl l
  have u := y.readings h v rfl
  exact ⟨c.owns.less,ord_mem h.1.1 l,c.owns.labels,c.owns.tuples,
    ⟨c.trans,c.target,c.arrow,y.tuples,column_product h v y.tuples y.tuples c.owns.src,
      c.owns.src,c.owns.dst,r.labelImage y.crit (chartBase.rank h v) y.tuples,
      r.edge.table,r.edge.table₂,u.1,u.2⟩,c.classes,c.fixes,c.jump,c.span⟩

theorem returnCut.through {g₀ g₁ : V.obj}
    (s : returnCut V A κ ℓ i I K E F W q B f L g₀)
    (a : returnCut V Q κ ℓ f I K E F L g₀ T j U g₁)
    (m : V.mem Q A) : returnCut V Q κ ℓ i I K E F W q T j U g₁ :=
  ⟨a.source,a.target,a.arrow,a.image.trans (s.restriction _ m),
    fun _ y => (a.restriction _ y).trans (s.restriction _ (s.source _ m _ y)),
    a.fixes,a.jump,a.span,a.classes,fun _ x => s.included _ (a.included _ x),
    fun _ x => (a.agrees _ x).trans (s.agrees _ (a.included _ x))⟩

end IU13B2.Dyadic.InternalTree.Loom
