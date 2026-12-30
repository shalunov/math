import B2RegularFoldCommon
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


variable {s₁ : returnData V} {C C' : V.obj}

def returnData.nested (s : returnData V) (X T' i' A k w f u D N Q π Y C : V.obj) :=
  ∃ T i W p, (s.lower f u).edge X A k (lowered V f u w) T i W p ∧
    ∃ j Z p' Y' v r c, Elementary V (V.app i D) (V.app i' D) j ∧
      V.mem Z (V.app i D) ∧ V.app j Z = Y ∧ stageChart V Q Z p' ∧
      V.app j (lowered V f u w) = w ∧
      protectedFold V T' (V.app i' D) Y Q (V.app i D) j Z p' (lowered V f u w)
        π N (lowered V f u C) Y' v r c ∧
      retainedChart V Q Y' Y v π c (V.app f w) u (V.app f C) (lowered V f u C) ∧
      V.app c (lowered V f u C) = C ∧ V.app c (lowered V f u w) = w

theorem returnData.dropped.nest (z : s₁.dropped X T' i' A k w f u D N Q π Y)
    (d : V.mem D X) (b' : V.isTrans T') (ma : rankMargin V T' (V.app i' D) Y α)
    (t : stageTower V T') (wx : V.mem w T') (hw : Inaccessible V w) (wa : V.mem w α)
    (qm : V.mem Q (V.app f T')) (ft : V.isTrans (V.app f T'))
    (wt : V.mem (V.app f w) (V.app f s₁.B)) (ct : V.mem C T') (hc : stageLevel V T' w C)
    (cf : V.mem (V.app f C) (V.app f s₁.B)) (tr : V.isTrans (V.app f s₁.B))
    (cp : V.app π (V.app f C) = C)
    (prev : retainedChart V Q Y' Y v π c (V.app f w) u (V.app f C) (lowered V f u C)) :
    s₁.nested X T' i' A k w f u D N Q π Y C := by
  obtain ⟨T,i,W,p,ed,_,⟨_,_,_,y,_,_,_,s'⟩,pos⟩ := z
  obtain ⟨j,Z,p',C₀,Y₀,v₁,r₁,c₀,e,zm,eq,s₀,jw,fr,vw,pu⟩ :=
    pos.segment ed.1.arrow ed.1.target b' d y ma hw wa qm ft wt s'
  have km : V.mem (lowered V f u w) (V.app i D) := by
    apply y _ zm
    unfold lowered
    rw [← pu _ wt]
    exact (s₀.arrow.1.2 _ prev.width).1
  obtain ⟨q,h,m,l⟩ := fr.match y e zm s₀.target eq ma t wx km jw hw wa ct hc cp prev.domain
    (pu _ cf) (fun _ b => pu _ (tr _ cf _ b))
  subst C₀
  refine ⟨T,i,W,p,ed,j,Z,p',Y₀,v₁,r₁,c₀,e,zm,eq,s₀,jw,fr,
    ⟨fr.chart,prev.width,prev.ordinal,prev.domain,prev.levels,fr.member,?_,m,vw,l⟩,h,fr.width.trans jw⟩
  rw [vw]
  exact fr.low

end IU13B2.Dyadic.InternalTree.Loom
