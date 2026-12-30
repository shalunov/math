import B2FoldTruthOverlap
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


structure successivePosition (V : ZFCModel.{0}) (X T T' i i' f π u B D Q Y N w : V.obj) : Prop where
  witness : ∃ j g D' p, Elementary V T T' j ∧ Elementary V (V.app f T') T g ∧
    (∀ z, V.mem z X → V.app j (V.app i z) = V.app i' z) ∧
    (∀ x, V.mem x (V.app f T') → V.app j (V.app g x) = V.app π x) ∧
    D' = V.app g Q ∧ V.mem D' (V.app i D) ∧ V.app j D' = Y ∧
    V.mem g T ∧ V.mem p T ∧ stageChart V Q D' p ∧
    (∀ x, V.mem x Q → V.app p x = V.app g x) ∧
    V.mem (V.app f B) Q ∧ (∀ x, V.mem x (V.app f B) → V.app p x = V.app u x) ∧
    V.app j (lowered V f u w) = w ∧
    ∃ C Y' v r, foldedPosition V T Q D' p (lowered V f u w) N j T' C Y' v r ∧
      V.mem Y' N ∧ stageChart V Q Y' v ∧ V.app v (V.app f w) = lowered V f u w ∧
      ∃ S, V.mem S (V.app f T') ∧ stageLevel V (V.app f T') (V.app f w) S ∧
        V.mem S (V.app f B) ∧ V.app π S = V.app j C ∧ ∀ x, V.mem x S → V.app v x = V.app u x

theorem countedPosition.advance (r : countedPosition V X T T' i i' f π u B D Q Y)
    (h : Inaccessible V σ) (l : levels V σ H) (x : X = V.app H σ)
    (a : Elementary V X T i) (b : V.isTrans T)
    (a' : Elementary V X T' i') (b' : V.isTrans T')
    (d : V.mem D X) (p : stageLevel V T' α Y) (m : V.mem α T') (o : V.Ordinal α)
    (w₀ : Inaccessible V w) (w₁ : V.mem w α)
    (cp : chartOn V f T' π) (ch : chartHull V P A U f)
    (qm : V.mem Q (V.app f T')) (ta : V.mem T' A) (ba : V.mem B A) (wa : V.mem w A)
    (tb : V.isTrans B) (bt : V.mem B T') (wb : V.mem w B)
    (y : stageLevel V T' β B) (z : V.mem β T') (ob : V.Ordinal β) (wb' : V.mem w β)
    (sm : smallTransfer V T (lowered V f u w) N) :
    successivePosition V X T T' i i' f π u B D Q Y N w := by
  subst X
  obtain ⟨⟨j,g,D',p',ej,eg,ji,jg,dd,dm,jd,gm,pm,s₀,pg,bq,pu⟩⟩ := r
  have et := cp.elementary ch ta
  have ft := ch.trans ta b'
  have wt := b' _ bt _ wb
  have qw := (ch.c.reflects wa ba).mpr wb
  have eq := s₀.source _ bq _ qw
  have mk : V.app p' (V.app f w) = lowered V f u w := pu _ qw
  have c (x) (v : V.mem x Q) : V.app j (V.app p' x) = V.app π x := by
    rw [pg _ v]; exact jg _ (ft _ qm _ v)
  have jk : V.app j (lowered V f u w) = w := by
    rw [← mk,c _ eq,cp.read ch wa wt ta]
  have dz := b _ (a.1.2 _ d).1 _ dm
  have kt : V.mem (lowered V f u w) T := mk ▸ b _ dz _ (s₀.arrow.1.2 _ eq).1
  have c₀ := (innerGround.image h l a b).lists
  have w₂ : Inaccessible V (V.app j (lowered V f u w)) := by rwa [jk]
  obtain ⟨C,Y',v,r',fr⟩ := s₀.fixedDescent h l a b ej b' kt w₂ dz m o
    (by rwa [jd]) (by rwa [jk]) sm
  have tt := (stageTower.shift a' (l.trans h.1.1 (at_top _ _)) b' (rank_omega_mem h l)).mp
    (stageTower.rank h l)
  have ow := (foldCap.lower ej b b' c₀.omega kt w₂).1
  exact ⟨_,_,_,_,ej,eg,ji,jg,dd,dm,jd,gm,pm,s₀,pg,bq,pu,jk,_,_,_,_,fr,
    fr.descent.drop,fr.descent.chart.chart,fr.pinned _ eq mk,
    fr.overlap ej b' et ft tt ((ch.c.reflects ba ta).mpr bt) ((ch.c.reflects wa ta).mpr wt) kt ow
      ((cp.read ch wa wt ta).trans jk.symm) z ob (by rwa [jk]) (by rwa [cp.read ch ba bt ta])
      (ch.trans ba tb) bq s₀.source c pu⟩

end IU13B2.Dyadic.InternalTree.Loom
