import B2SegmentCopyRestriction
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


structure stageMediator (V : ZFCModel.{0}) (Q Y D v π a : V.obj) : Prop where
  graph : stageChart V Q Y v
  full : V.isTrans D
  lift : Elementary V Y D a
  square : ∀ x, V.mem x Q → V.app a (V.app v x) = V.app π x

theorem foldedPosition.mediator (h : foldedPosition V T D Z p k N j T' Q Y i π)
    (a : V.isTrans T) (b : V.isTrans T') (ej : Elementary V T T' j)
    (z : V.mem Z T) (y : V.isTrans (V.app j Z))
    (m : ∀ x, V.mem x D → V.app j (V.app p x) = V.app u x) :
    ∃ c, stageMediator V D Y (V.app j Z) i u c ∧
      ∀ x, V.mem x Y → V.app c x = V.app j (V.app π x) := by
  obtain ⟨g,t,l⟩ := fixedRestrict ej a b z
  obtain ⟨c,d,r⟩ := actual_elementary_composition h.descent.chart.embedding t
  have f (x) (v : V.mem x Y) : V.app c x = V.app j (V.app π x) :=
    (r _ v).trans (l _ (h.descent.chart.embedding.1.2 _ v).1)
  refine ⟨c,⟨h.descent.chart.chart,y,d,?_⟩,f⟩
  intro x v
  rw [f _ (h.descent.chart.chart.arrow.1.2 _ v).1,h.descent.chart.commutes _ v,m _ v]

theorem stageMediator.carry (p₀ : stageMediator V Q Y D v π c)
    (t : V.mem x Q) :
    V.mem (V.app v x) Y ∧ V.app c (V.app v x) = V.app π x :=
  ⟨(p₀.graph.arrow.1.2 _ t).1,p₀.square _ t⟩

theorem stageMediator.reflect (p₀ : stageMediator V Q Y D v π c)
    (t : V.mem x Q) (u : V.mem y Y) (eq : V.app π x = V.app c y) :
    V.app v x = y :=
  p₀.lift.2.1 _ _ (p₀.graph.arrow.1.2 _ t).1 u ((p₀.square _ t).trans eq)

end IU13B2.Dyadic.InternalTree.Loom
