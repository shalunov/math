import B2SegmentCopyFixed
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


theorem segmentTower.restrict (s₁ : segmentTower V T' V.omega)
    (a : V.isTrans T) (b : V.isTrans T') (ej : Elementary V T T' j)
    (z : V.mem Z T) (tz : V.isTrans Z) (ty : V.isTrans (V.app j Z))
    (u : V.mem α T') (o : V.Ordinal α) (w : V.mem V.omega α)
    (r : stageRegular V T' α) (y : stageLevel V T' α (V.app j Z))
    (m : V.mem k Z) (ok : V.Ordinal k)
    (l : V.mem Q Z) (p : stageLevel V T' (V.app j k) (V.app j Q)) :
    stageTower V Z ∧ stageLevel V Z k Q := by
  obtain ⟨i,e,eq⟩ := fixedRestrict ej a b z
  obtain ⟨d,law⟩ := s₁ _ u o w r _ (ej.1.2 _ z).1 y
  have d₀ := (stageTower.shift e tz ty m).mpr d
  have ax := (ej.mem_iff (a _ z _ m) z).mpr m
  have pl := (law _ ax (ej.map_ordinal b (a _ z _ m) ok)).2 _ (ej.1.2 _ (a _ z _ l)).1 p
  exact ⟨d₀,(stageLevel.image e tz ty m l).mpr (by rw [eq _ m,eq _ l]; exact pl.2)⟩

theorem foldedPosition.retain (p₀ : foldedPosition V T D Z p k N j T' Q Y i π)
    (s₁ : segmentTower V T' V.omega) (a : V.isTrans T) (b : V.isTrans T')
    (ej : Elementary V T T' j) (z : V.mem Z T) (tz : V.isTrans Z) (ty : V.isTrans (V.app j Z))
    (u : V.mem α T') (o : V.Ordinal α) (w : V.mem V.omega α)
    (r : stageRegular V T' α) (y : stageLevel V T' α (V.app j Z))
    (m : V.mem k Z) (ok : V.Ordinal k) :
    V.mem Q Y ∧ stageLevel V Y k Q ∧ V.app π Q = Q := by
  obtain ⟨d,h⟩ := s₁.restrict a b ej z tz ty u o w r y m ok p₀.strict p₀.image
  have v := p₀.descent
  exact stageTower.fixedRank v.chart.embedding v.chart.chart.target tz d v.width ok v.fixed
    p₀.strict h v.chart.cover v.chart.fixed

end IU13B2.Dyadic.InternalTree.Loom
