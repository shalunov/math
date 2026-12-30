import B2UpperRowsStep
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


theorem returnCut.fullReply {g₀ : V.obj}
    (r : returnCut V A κ ℓ i I K E F W q B f L g₀)
    (c : subtreeCarrier V X T i κ ℓ I K Z P E F W q) (a : V.mem A X)
    (m₀ : V.mem m A) (q₀ : V.mem Q X)
    (b : V.mem D A) (d : V.sub D Q) (y : V.atPair (V.app f D) (V.app f m) x) :
    V.atPair (V.app i Q) (V.app i m) x := by
  have s := (c.arrow.sub_iff c.trans c.target (c.trans _ a _ b) q₀).mpr d
  rw [r.restriction _ b,r.restriction _ m₀] at y
  exact s _ y

theorem axisHeights.subset (h : axisHeights V δ ξ χ H κ Y η)
    (v : levels V δ W) (q₀ : V.sub Q (V.app W δ)) : V.mem Q (V.app H χ) := by
  have d := h.size.1.1.1
  have e := d _ (d _ (d _ h.high _ h.room.lower) _ h.target) _ h.lower
  rw [← h.levelsOk.agree v h.size.1.1 (below_top e) (at_top _ _)] at q₀
  exact rank_subset_mem h.levelsOk (column_level h.levelsOk e) q₀

theorem axisHeights.tower (h : axisHeights V δ ξ χ H κ Y η) :
    stageTower V (V.app H χ) :=
  (rowLimit.card h.size.1 h.levelsOk h.size.2).tower

end IU13B2.Dyadic.InternalTree.Loom
