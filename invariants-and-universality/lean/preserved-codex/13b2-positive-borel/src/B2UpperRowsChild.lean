import B2UpperRowsRecalibrate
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


variable {g₀ : V.obj}
theorem nestedPair.largeChild
    (h : ampleCarrier V δ W X) (t : stageTower V X) (s : segmentTower V X V.omega)
    (a : Inaccessible V σ) (ad : V.mem σ δ)
    (b : Inaccessible V η) (ba : V.mem η σ)
    (o : Inaccessible V w) (wa : V.mem w σ)
    (k' : V.mem μ η) (l : V.mem η ℓ)
    (c : subtreeCarrier V X T i κ ℓ I K Z P E F L q)
    (r : returnCut V (V.app W σ) κ ℓ i I K E F L q Q f N g₀)
    (g : nestedPair V (V.app W σ) Q W ℓ β η μ w δ) :
    ∃ Y j, cutStep V X T Y j w (fun v => V.mem v ℓ) ∧
      ∃ U i', V.mem U (V.app W δ) ∧ V.mem i' (V.app W δ) ∧
        cutStep V (V.app W σ) Q U i' w (fun v => V.mem v ℓ) ∧
        U = V.app j (V.app W σ) ∧ ∀ x, V.mem x (V.app W σ) → V.app i' x = V.app j x := by
  obtain ⟨d,T₀,i₀,W',q',form,D,R',α,r₀,U,p,i',_,_,_,_,_,oldU,_,oldi,_,
    e₁,e₂,_,_,_,C,cy,cu,cr,cs,_⟩ := g
  have old : lowCopy V (V.app W η) d.B d.f μ w d.I d.K d.Z d.P d.E d.F d.L d.q :=
    form.2.2.2.1
  have small : ∀ x ∈ lowData (V := V) d.B d.f w d.I d.P d.E d.F d.L d.q, V.mem x Q :=
    form.2.2.2.2.1
  have ed := h.large.1.1.1 _ ad _ ba
  obtain ⟨H₁,v₁⟩ := h.base.restrict h.large.1.1 ed
  obtain ⟨H₂,v₂⟩ := h.base.restrict h.large.1.1 ad
  have r₁ := h.base.agree v₁ h.large.1.1 (below_top ed) (at_top _ _)
  have r₂ := h.base.agree v₂ h.large.1.1 (below_top ad) (at_top _ _)
  have low := old.recalibrate e₂ e₁ form.2.2.2.2.2 b v₁ r₁
  have m := h.contains _ (column_level h.base ad)
  have v := h.contains _ (h.base.ordinals h.large.1.1 (at_top _ _) _ ad)
  have z := stageLevel.inLarger h.large h.base ad h.contains
  have p₀ := (c.arrow.1.2 _ m).1
  rw [← r.image] at p₀
  have wq := small w (by simp [lowData])
  obtain ⟨ct,tt⟩ := r.outerLevel c a m v z t s o.1.1 wq cy cr
  obtain ⟨Y,j,L',p',high,r'⟩ := low.liftRows a v₂ r₂ h
    (h.large.1.1.1 _ ad _ wa) ad e₁.owns.crit
  obtain ⟨yt,ty⟩ := r'.outerLevel high a m v z t s o.1.1
    (by
      obtain ⟨_,u,_,_,_,_,rfl,_⟩ := cs
      exact e₁.target _ u _ (at_top _ _)) cu cs
  have up := c.target _ p₀
  refine ⟨Y,j,?_,U,i',oldU,oldi,?_,r'.image,r'.restriction⟩
  · exact ⟨μ,η,_,_,_,_,_,_,_,_,_,_,_,_,_,C,high,r'.through e₂ form.2.2.2.2.2,old.bridge,
      h.contains _ (column_level h.base ed),h.contains _ (h.base.ordinals h.large.1.1 (at_top _ _) _ ed),
      stageLevel.inLarger h.large h.base ed h.contains,b.1.1,widthGuard.down b _,k',l,
      up _ (small _ (by simp [lowData])),up _ (small _ (by simp [lowData])),up _ wq,
      up _ (small _ (by simp [lowData])),o.1.1,widthGuard.down o _,ct,tt,yt,ty⟩
  have n := stageLevel.rank a v₂ ba
  rw [← h.base.agree v₂ h.large.1.1 (below_top ad) (below_top ba)] at n
  exact ⟨μ,η,_,_,_,_,_,_,_,_,_,_,_,_,_,C,e₁,e₂,old.bridge,form.2.2.2.2.2,
    by rw [r₂]; exact v₂.ordinals a.1.1 (at_top _ _) _ ba,
    by rwa [r₂],b.1.1,widthGuard.down b _,k',l,
    small _ (by simp [lowData]),small _ (by simp [lowData]),wq,
    small _ (by simp [lowData]),o.1.1,widthGuard.down o _,cy,cr,cu,cs⟩

end IU13B2.Dyadic.InternalTree.Loom
