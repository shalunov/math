import B2PolicyMovesInternal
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


variable {g₀ : V.obj} {D₀ : returnData V}
theorem returnData.formed.action
    (h : D₀.formed Q (V.app W η) A μ w Y j N p) (r : sharedRank V Q Y w)
    (u : ampleCarrier V δ W X) (t : stageTower V X) (s : segmentTower V X V.omega)
    (c : subtreeCarrier V X T i κ ℓ I K Z P E F L q)
    (f₀ : returnCut V (V.app W σ) κ ℓ i I K E F L q Q f U g₀)
    (a : Inaccessible V σ) (sd : V.mem σ δ)
    (b : Inaccessible V η) (ed : V.mem η δ) (el : V.mem η ℓ) (m : V.mem μ η)
    (d : V.mem w δ) (g : widthGuard V T V.omega w)
    (a₁ : V.mem (V.app W η) Q) (a₂ : V.mem η Q) (a₃ : stageLevel V Q η (V.app W η))
    (s' : segmentTower V Q V.omega) :
    ∃ B i' L' p', D₀.edge X (V.app W η) μ w B i' L' p' ∧
      cutStep V X T B i' w (fun x => V.mem x ℓ) := by
  have v := u.base
  obtain ⟨H₁,v₁⟩ := v.restrict u.large.1.1 ed
  have e := v.agree v₁ u.large.1.1 (below_top ed) (at_top _ _)
  have k := v.ordinals u.large.1.1 (below_top ed) _ m
  have z := u.contains _ (column_level v ed)
  have y := u.contains _ (v.ordinals u.large.1.1 (at_top _ _) _ ed)
  have x := stageLevel.inLarger u.large v ed u.contains
  have base : lowCopy V (V.app W η) D₀.B D₀.f μ w D₀.I D₀.K D₀.Z D₀.P D₀.E D₀.F D₀.L D₀.q :=
    h.2.2.2.1
  obtain ⟨B,i',L',p',c',r'⟩ := base.liftRows b v₁ e u d ed k
  have ext : D₀.edge X (V.app W η) μ w B i' L' p' := ⟨c',r'⟩
  obtain ⟨C,cy,cu,cr,cs⟩ := returnData.across h.1 ext r base b a₁ z a₂ y a₃ x s' s t k
  have pre : ∀ y ∈ lowData (V := V) D₀.B D₀.f w D₀.I D₀.P D₀.E D₀.F D₀.L D₀.q, V.mem y Q :=
    h.2.2.2.2.1
  have sx := u.contains _ (column_level v sd)
  have wt := pre w (by simp [lowData])
  obtain ⟨ct,tt⟩ := f₀.outerLevel c a sx
    (u.contains _ (v.ordinals u.large.1.1 (at_top _ _) _ sd))
    (stageLevel.inLarger u.large v sd u.contains) t s base.ordinal wt cy cr
  have qt := (c.arrow.1.2 _ sx).1
  rw [← f₀.image] at qt
  have up := c.target _ qt
  exact ⟨B,i',L',p',ext,μ,η,_,_,_,_,_,_,_,_,_,_,_,_,_,C,c',r',base.bridge,z,y,x,
    b.1.1,widthGuard.down b _,m,el,up _ (pre _ (by simp [lowData])),
    up _ (pre _ (by simp [lowData])),up _ wt,up _ (pre _ (by simp [lowData])),
    base.ordinal,g,ct,tt,cu,cs⟩

end IU13B2.Dyadic.InternalTree.Loom
