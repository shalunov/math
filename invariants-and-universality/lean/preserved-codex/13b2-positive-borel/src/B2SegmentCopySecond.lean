import B2SegmentCopyMediator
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


structure retainedChart (V : ZFCModel.{0}) (Q Y D v π a w u S C : V.obj) : Prop where
  mediation : stageMediator V Q Y D v π a
  width : V.mem w Q
  ordinal : V.Ordinal w
  domain : V.mem S Q
  levels : stageLevel V Q w S
  count : V.mem C Y
  cut : stageLevel V Y (V.app v w) C
  matchCut : V.app v S = C
  matchWidth : V.app v w = V.app u w
  agreement : ∀ x, V.mem x S → V.app v x = V.app u x

theorem successivePosition.retain (r : successivePosition V X T T' i i' f π u B D Q Y N w)
    (h : Inaccessible V σ) (l : levels V σ H) (x : X = V.app H σ)
    (a : Elementary V X T i) (b : V.isTrans T)
    (a' : Elementary V X T' i') (b' : V.isTrans T')
    (d : V.mem D X) (p₀ : stageLevel V T' α Y) (m : V.mem α T') (o : V.Ordinal α)
    (w₀ : Inaccessible V w) (w₁ : V.mem w α) (reg : stageRegular V T' α)
    (y : V.isTrans Y) (qm : V.mem Q (V.app f T')) (tx : V.isTrans (V.app f T'))
    (wt : V.mem (V.app f w) (V.app f B))
    (cp : Elementary V (V.app f T') T' π) (read : V.app π (V.app f w) = w) :
    ∃ Y' v c S C, V.mem Y' N ∧ retainedChart V Q Y' Y v π c (V.app f w) u S C ∧
      V.app c (V.app u (V.app f w)) = w ∧ V.mem S (V.app f B) ∧
      stageLevel V (V.app f T') (V.app f w) S := by
  subst X
  obtain ⟨⟨j,g,Z,p,ej,_,_,jg,_,dm,jd,_,_,s₀,pg,bq,pu,jk,C,Y',v,r',fr,
    dn,_,vw,S,st,sq,sb,si,ag⟩⟩ := r
  subst Y
  have dz := b _ (a.1.2 _ d).1 _ dm
  have fw := s₀.source _ bq _ wt
  have k₁ : V.app p (V.app f w) = lowered V f u w := pu _ wt
  have km : V.mem (lowered V f u w) Z := k₁ ▸ (s₀.arrow.1.2 _ fw).1
  have kt := b _ dz _ km
  have k₂ : Inaccessible V (V.app j (lowered V f u w)) := by rwa [jk]
  have ok := (foldCap.lower ej b b' (innerGround.image h l a b).lists.omega kt k₂).1
  have c₀ := segmentTower.image h l a' b'
  obtain ⟨cm,cl,cf⟩ := fr.retain c₀ b b' ej dz s₀.target y m o
    (o.1 _ w₁ _ w₀.2.1) reg p₀ km ok
  obtain ⟨c,t,law⟩ := fr.mediator b b' ej dz y (u := π) (by
    intro z zq
    rw [pg _ zq,jg _ (tx _ qm _ zq)])
  have sm := s₀.source _ bq _ sb
  have eq := t.reflect sm cm (by rw [law _ cm,cf,si])
  have wo : V.Ordinal (V.app f w) := by
    have el := innerEmbedding.ofFull cp tx b'
    have form : relativeTicket V (fun _ h => V.Ordinal (h 0)) :=
      relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
    exact (el.read form (V.env (V.app f w)) (fun _ => tx _ qm _ fw)).mpr
      (show V.Ordinal (V.app π (V.app f w)) by rw [read]; exact w₀.1.1)
  have sl := (stageLevel.image t.graph.arrow s₀.source t.graph.target fw sm).mpr (by rwa [eq,vw])
  refine ⟨_,_,_,_,_,dn,⟨t,fw,wo,sm,sl,cm,by rwa [vw],eq,vw,ag⟩,?_,sb,sq⟩
  exact (congrArg (V.app c) vw.symm).trans ((t.square _ fw).trans read)

end IU13B2.Dyadic.InternalTree.Loom
