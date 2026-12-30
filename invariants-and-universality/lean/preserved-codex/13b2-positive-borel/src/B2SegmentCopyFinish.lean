import B2SegmentCopyPin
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


variable {s₁ : returnData V} {C M₁ M₂ : V.obj}

theorem returnData.dropped.matching
    (z : s₁.dropped X T' i' A k w f u D N Q π Y)
    (a : Inaccessible V η) (l : V.mem η X) (ax : V.mem A X) (la : stageLevel V X η A)
    (b : segmentTower V X V.omega) (t : stageTower V X)
    (ar : Elementary V X T' i') (tx : V.isTrans X) (tt : V.isTrans T')
    (d : V.mem D X) (y : stageLevel V T' α Y) (ty : V.isTrans Y)
    (am : V.mem α T') (o : V.Ordinal α) (reg : stageRegular V T' α)
    (hw : Inaccessible V w) (wa : V.mem w α)
    (e : Elementary V M₁ N u) (tm : V.isTrans M₁) (tn : V.isTrans N)
    (bf : V.mem (V.app f s₁.B) M₁) (bt : V.isTrans (V.app f s₁.B))
    (wb : V.mem (V.app f w) (V.app f s₁.B)) (cb : V.mem (V.app f C) (V.app f s₁.B))
    (cl : stageLevel V (V.app f s₁.B) (V.app f w) (V.app f C))
    (qm : V.mem Q (V.app f T')) (ft : V.isTrans (V.app f T'))
    (fw : V.Ordinal (V.app f w)) (cp : V.app π (V.app f C) = C)
    (ct : V.mem C T') (hc : stageLevel V T' w C) :
    ∃ Y' v c, V.mem Y' N ∧ retainedChart V Q Y' Y v π c (V.app f w) u (V.app f C) (lowered V f u C) ∧
      V.app v (V.app f C) = lowered V f u C ∧ V.app c (lowered V f u C) = C ∧
      V.app c (lowered V f u w) = w := by
  obtain ⟨T,i,W,p,ed,_,_,pos⟩ := z
  obtain ⟨⟨j,g,Z,p',ej,_,_,jg,_,dm,jd,_,_,s₀,pg,bq,pu,jk,C₀,Y',v,r',fr,
    dn,_,_,_⟩⟩ := pos
  subst Y
  have eq (x) (m : V.mem x Q) : V.app j (V.app p' x) = V.app π x := by
    rw [pg _ m]; exact jg _ (ft _ qm _ m)
  have km : V.mem (lowered V f u w) Z := by
    unfold lowered
    rw [← pu _ wb]
    exact (s₀.arrow.1.2 _ (s₀.source _ bq _ wb)).1
  have ok := e.map_ordinal tn (tm _ bf _ wb) fw
  have eqC := ed.sameLevel b a l ax la e tm tn bf bt wb cb cl ok fr.rank fr.low
  have s' := (segmentTower.shift ar tx tt (tx _ l _ a.2.1)).mp b
  have t' := (stageTower.shift ar tx tt l).mp t
  have dz := ed.1.target _ (ed.1.arrow.1.2 _ d).1 _ dm
  obtain ⟨c,h,v₀,e₀,w₀⟩ := fr.align ej ed.1.target tt dz s₀.target ty s' t' am o reg y hw wa
    km jk ok ct hc bt bq wb cb s₀.source fw eq cp eqC pu rfl
  subst C₀
  exact ⟨Y',v,c,dn,h,v₀,e₀,w₀⟩

end IU13B2.Dyadic.InternalTree.Loom
