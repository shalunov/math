import B2RegularFoldOriginal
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


theorem rankMargin.agree (r : rankMargin V X B D α)
    (w : V.mem k α) (o : V.Ordinal k) (q : V.mem Q B) (l : stageLevel V B k Q) :
    V.mem Q X ∧ stageLevel V X k Q ∧ V.mem Q D ∧ stageLevel V D k Q := by
  obtain ⟨C,a,b,c,h,t⟩ := r.lowerRank _ w o
  have y := r.closure.2.2.2.1.unique (r.trans _ r.height _ w) o q l (r.trans _ r.strict _ c) t
  subst Q
  exact ⟨a,b,c,h⟩

theorem foldedPosition.compress (p₀ : foldedPosition V T A Z p k N j B Q Y i π)
    (a : V.isTrans T) (e : Elementary V T B j)
    (z : V.mem Z T) (tz : V.isTrans Z) (m : V.mem k T)
    (r : rankMargin V X B (V.app j Z) α) (w : Inaccessible V (V.app j k))
    (u : V.mem (V.app j k) α) :
    V.mem Q Y ∧ stageLevel V Y k Q ∧ V.app π Q = Q ∧
    V.mem (V.app j Q) X ∧ stageLevel V X (V.app j k) (V.app j Q) := by
  have d := p₀.descent
  have ca := (regularClosure.shift e a r.trans m).mpr r.closure
  have o := (foldCap.lower e a r.trans ca.1 m w).1
  obtain ⟨q,g,_,h⟩ := r.agree u w.1.1 (e.1.2 _ p₀.rank).1 p₀.image
  obtain ⟨b,t,y⟩ := fixedRestrict e a r.trans z
  have km : V.mem k Z := (e.mem_iff m z).mp (r.level.ordinalSub r.ord r.trans r.height _ u)
  have s₁ := (stageTower.shift t tz r.small km).mpr r.lower.2.2.2.1
  have l := (stageLevel.image t tz r.small km p₀.strict).mpr (by rw [y _ km,y _ p₀.strict]; exact h)
  obtain ⟨c,c',f⟩ := stageTower.fixedRank d.chart.embedding d.chart.chart.target tz s₁ d.width o d.fixed
    p₀.strict l d.chart.cover d.chart.fixed
  exact ⟨c,c',f,q,g⟩

end IU13B2.Dyadic.InternalTree.Loom
