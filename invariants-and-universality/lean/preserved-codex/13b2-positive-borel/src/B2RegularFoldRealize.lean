import B2RegularFoldPrescribed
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


theorem successivePosition.segment (r : successivePosition V X T T' i i' f π u B D Q Y N w)
    (a : Elementary V X T i) (b : V.isTrans T) (b' : V.isTrans T')
    (d : V.mem D X) (y : V.isTrans (V.app i D))
    (ma : rankMargin V T' (V.app i' D) Y α)
    (w₀ : Inaccessible V w) (w₁ : V.mem w α)
    (qm : V.mem Q (V.app f T')) (tx : V.isTrans (V.app f T'))
    (wt : V.mem (V.app f w) (V.app f B))
    (tr : smallTransfer V (V.app i D) (lowered V f u w) N) :
    ∃ j Z p C Y' v r₀' c, Elementary V (V.app i D) (V.app i' D) j ∧
      V.mem Z (V.app i D) ∧ V.app j Z = Y ∧
      stageChart V Q Z p ∧ V.app j (lowered V f u w) = w ∧
      protectedFold V T' (V.app i' D) Y Q (V.app i D) j Z p (lowered V f u w) π N C Y' v r₀' c ∧
      V.app v (V.app f w) = V.app u (V.app f w) ∧
      ∀ x, V.mem x (V.app f B) → V.app p x = V.app u x := by
  obtain ⟨⟨g,g₁,Z,p,eg,_,gi,jg,_,dm,jd,_,_,s₀,pg,bq,pu,jk,_⟩⟩ := r
  obtain ⟨j,e,eq⟩ := fixedRestrict eg b b' (a.1.2 _ d).1
  rw [gi _ d] at e
  have fw := s₀.source _ bq _ wt
  have k₁ : V.app p (V.app f w) = lowered V f u w := pu _ wt
  have km : V.mem (lowered V f u w) Z := k₁ ▸ (s₀.arrow.1.2 _ fw).1
  have kt := y _ dm _ km
  have jw := (eq _ kt).trans jk
  have jz := (eq _ dm).trans jd
  have cp (x) (xq : V.mem x Q) : V.app j (V.app p x) = V.app π x := by
    rw [eq _ (y _ dm _ (s₀.arrow.1.2 _ xq).1),pg _ xq,jg _ (tx _ qm _ xq)]
  obtain ⟨C,Y',v,r',c,f₀⟩ := ma.descent y e dm jz s₀ cp kt (by rwa [jw]) (by rwa [jw]) tr
  exact ⟨j,Z,p,C,Y',v,r',c,e,dm,jz,s₀,jw,f₀,f₀.descent.pinned _ fw k₁,pu⟩

end IU13B2.Dyadic.InternalTree.Loom
