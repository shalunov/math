import B2RebaseReindex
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



structure raisedCopy (V : ZFCModel.{0}) (X D Y A B f k ℓ I K Z P E F L q : V.obj) : Prop where
  witness : ∃ T i W p, subtreeCarrier V X T i k ℓ I K Z P E F W p ∧
    returnCut V A k ℓ i I K E F W p B f L q ∧ smallTransfer V T ℓ Y ∧
    ∃ j, Elementary V D (V.app i D) j ∧
      (∀ x, V.mem x D → V.app j x = V.app i x) ∧
      V.isTrans (V.app i D) ∧ V.app j A = B ∧
      (∀ x, V.mem x A → V.app j x = V.app f x) ∧
      V.sub ℓ (V.app j k) ∧ smallTransfer V (V.app i D) ℓ Y

theorem lowCopy.restrict (c : lowCopy V A B f k ℓ I K Z P E F L q)
    (h : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (w : Inaccessible V σ) (v' : levels V σ H') (x : X = V.app H' σ)
    (l : V.mem ℓ Y) (y : V.isTrans Y) (d : stageDecoder V Y)
    (t : V.isTrans D) (r : V.mem D X) (s' : V.mem Y D)
    (m : V.mem A D) (u : V.mem k A) (b : V.mem B Y) :
    raisedCopy V X D Y A B f k ℓ I K Z P E F L q := by
  subst X A
  have z := v'.trans w.1.1 (at_top _ _) _ r
  have j₁ := levelsHeight v' w.1.1 c.ordinal (z _ (t _ s' _ l))
  obtain ⟨T,i,W,p,o,b₁⟩ := c.lift h v rfl w v' j₁ (z _ m) u
  have q₁ := o.transfer b₁ (scaleCodes.rank w v') (z _ m) u c.ordinal
    (stageSquare.rank v h (levelsHeight v h.1.1 (ord_mem c.ordinal c.smaller) u) _) b l y d
  obtain ⟨j,e,p'⟩ := fixedRestrict o.arrow o.trans o.target r
  have tr : relativeTicket V (fun _ s => V.isTrans (s 0)) := by
    unfold IU16410.Sets.isTrans
    repeat' first | apply relativeTicket.inside | apply relativeTicket.mem
  have ti := ((innerEmbedding.ofFull o.arrow o.trans o.target).read tr (V.env D) (fun _ => r)).mp t
  have inc := o.target _ (o.arrow.1.2 _ r).1
  refine ⟨_,_,_,_,o,b₁,q₁,j,e,p',ti,(p' _ m).trans b₁.image.symm,
    fun _ v => (p' _ (t _ m _ v)).trans (b₁.restriction _ v).symm,?_,
    fun _ v h => q₁.1 _ (inc _ v) h,fun _ a t _ m => q₁.2 _ (inc _ a) t _ (inc _ m)⟩
  rw [p' _ (t _ m _ u),← b₁.restriction _ u]
  exact b₁.jump

end IU13B2.Dyadic.InternalTree.Loom
