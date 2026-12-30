import B2DistantSeed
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


variable {D₀ : returnData V} {p' : V.obj}
theorem upperPath.splice (path : upperPath V D T i δ W)
    (h : D₀.formed (V.app i (V.app W σ)) A (V.app W σ) μ w Y j N p)
    (r : sharedRank V (V.app i (V.app W σ)) Y w)
    (a : Inaccessible V σ) (sd : V.mem σ δ)
    (b : Inaccessible V η) (el : V.mem η ℓ) (es : V.mem η σ) (m : V.mem μ η)
    (g : widthGuard V T V.omega w)
    (mt : V.mem A T) (lev : stageLevel V T η A)
    (z : V.mem A X) (y : V.mem η X) (x : stageLevel V X η A)
    (s : segmentTower V X V.omega) (t : stageTower V X) (k : V.mem μ A)
    (ext : D₀.edge X A μ w B i' L' p') : cutStep V X T B i' w (fun x => V.mem x ℓ) := by
  obtain ⟨a₁,a₃,a₂⟩ := path.lower a sd es mt lev
  have base : lowCopy V A D₀.B D₀.f μ w D₀.I D₀.K D₀.Z D₀.P D₀.E D₀.F D₀.L D₀.q :=
    h.2.2.2.1
  have s' := (path.window a sd).2.2.2.2
  obtain ⟨C,cy,cu,cr,cs⟩ := returnData.across h.1 ext r base b a₁ z a₂ y a₃ x s' s t k
  have pre : ∀ y ∈ lowData (V := V) D₀.B D₀.f w D₀.I D₀.P D₀.E D₀.F D₀.L D₀.q, V.mem y (V.app i (V.app W σ)) :=
    h.2.2.2.2.1
  have wt := pre w (by simp [lowData])
  obtain ⟨ct,tt⟩ := path.expand a sd wt base.ordinal cy cr
  have up := path.target _ (path.level a sd).2.2.2.1
  obtain ⟨c',r'⟩ := ext
  exact ⟨μ,η,_,_,_,_,_,_,_,_,_,_,_,_,_,C,c',r',base.bridge,z,y,x,
    b.1.1,widthGuard.down b _,m,el,up _ (pre _ (by simp [lowData])),
    up _ (pre _ (by simp [lowData])),up _ wt,up _ (pre _ (by simp [lowData])),
    base.ordinal,g,ct,tt,cu,cs⟩

end IU13B2.Dyadic.InternalTree.Loom
