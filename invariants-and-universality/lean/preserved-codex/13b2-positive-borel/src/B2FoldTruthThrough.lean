import B2FoldTruthExtract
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


theorem stageChart.foldThrough (r : stageChart V D Z j) (c : chartLists V X)
    (l : foldLaw V X V.omega) (o : V.Ordinal k) (z : V.mem Z X)
    (w : widthGuard V X V.omega k) (m : V.mem k Z) (s' : smallTransfer V X k N)
    (a : V.mem Q X) (t : V.isTrans Q) (u : V.sub Q Z) (b : V.sub k Q)
    (p : V.mem f X) (q : V.Map f Q k) (d : V.InjOn f Q) :
    ∃ Y i π, internalFold V X D Z j Q k N Y i π := by
  have inp : foldInput V X V.omega D Z j Q k :=
    ⟨w,r.source,r.target,r.arrow.1,foldCount.iff.mpr r.inside,foldCount.iff.mpr r.small,
      t,u,b,m,_,p,q,(foldInj.iff q).mpr d⟩
  obtain ⟨Y,y,i,h,π,e,g,v,x⟩ := l _ (c.trans _ z _ m) o _ (c.trans _ z _ r.small.1)
    _ z _ (c.trans _ z _ r.inside.1) _ a inp
  obtain ⟨fc,km,fk,mg,og⟩ := x.chart c y z r
  have tr := s'.2 _ y fc.chart.target _ v mg og
  exact ⟨Y,i,π,fc,y,h,e,km,fk,tr.1,g,v,tr.2,mg,og⟩

end IU13B2.Dyadic.InternalTree.Loom
