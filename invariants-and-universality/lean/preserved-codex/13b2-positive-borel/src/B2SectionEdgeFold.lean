import B2SectionEdgeWidth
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


theorem representedSegment.dropChart (r : representedSegment V T j D Q π Z p)
    (target : V.isTrans D) (strict : strictCarrier V B)
    (e : innerEmbedding V T B j) (u' : stageChart V Q Z p)
    (k₁ : V.mem k T) (o : V.Ordinal k) (w : widthGuard V T V.omega k)
    (km : V.mem (V.app j k) D)
    (qm : V.mem Z₀ T) (im : V.mem (V.app j Z₀) D)
    (lv : stageLevel V B (V.app j k) (V.app j Z₀))
    (tr : smallTransfer V T k N) :
    ∃ Y i c, V.mem Y N ∧ stageMediator V Q Y D i π c ∧
      V.sub Z₀ Y ∧ ∀ z, V.mem z Z₀ → V.app c z = V.app j z := by
  have h := (strict.pull e k₁).close
  have l := (e.read (stageLevel.ticket V 0 1)
    (push k (V.env Z₀)) (by rintro (_|n); exact k₁; exact qm)).mpr lv
  obtain ⟨Q',a,b,t,v,p₀,p₁,m,s'⟩ := h.2.2.1 _ k₁ o w
  obtain rfl := h.2.2.2.1.unique k₁ o a b qm l
  rw [← r.level] at km im
  have kz := (e.member k₁ r.inside).mp km
  have qz := (e.member a r.inside).mp im
  obtain ⟨Y,i,σ,d⟩ := u'.foldThrough (h.lists e.tx) h.2.1 o r.inside w kz tr a t
    (r.trans _ qz) v p₁ m ((foldInj.iff m).mp s')
  obtain ⟨j₀,y,g⟩ := strict.restrict e r.inside
  rw [r.level] at y
  obtain ⟨c,c',b₀⟩ := actual_elementary_composition d.chart.embedding y
  have law (x) (u : V.mem x Y) : V.app c x = V.app j (V.app σ x) :=
    (b₀ _ u).trans (g _ (d.chart.embedding.1.2 _ u).1)
  refine ⟨_,_,_,d.drop,⟨d.chart.chart,target,c',?_⟩,d.chart.cover,?_⟩
  · intro x n
    rw [law _ (d.chart.chart.arrow.1.2 _ n).1,d.chart.commutes _ n,r.read _ n]
  intro x n
  rw [law _ (d.chart.cover _ n),d.chart.fixed _ n]

end IU13B2.Dyadic.InternalTree.Loom
