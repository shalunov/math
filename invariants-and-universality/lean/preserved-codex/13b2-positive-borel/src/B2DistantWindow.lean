import B2DistantPath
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


theorem upperPath.window (p : upperPath V D T i δ W)
    (a : Inaccessible V σ) (sd : V.mem σ δ) :
    chartLists V (V.app i (V.app W σ)) ∧ omegaRosterClosed V (V.app i (V.app W σ)) ∧
    scaleCodes V (V.app i (V.app W σ)) ∧ hasDiagonal V (V.app i (V.app W σ)) ∧
    segmentTower V (V.app i (V.app W σ)) V.omega := by
  have v := p.root.base
  have o := p.root.large.1.1
  have od := p.source _ p.height _ p.root.large.2.1
  have md := p.root.contains _ (column_level v sd)
  obtain ⟨H₁,v₁⟩ := v.restrict o sd
  have eq := v.agree v₁ o (below_top sd) (at_top _ _)
  rw [eq] at md ⊢
  have t := v₁.trans a.1.1 (at_top _ _)
  have u := p.arrow.transitive p.source p.target md t
  obtain ⟨j,e,_⟩ := fixedRestrict p.arrow p.source p.target md
  have om := rank_omega_mem a v₁
  have c : widthClosed V D V.omega (V.app H₁ σ) :=
    fun _ f mf => returnClosed.rank a v₁ om _ _ od (fun _ z => z) _ f mf
  have r := (widthClosed.image p.arrow p.source p.target od md).mp c
  exact ⟨(chartBase.rank a v₁).lists t u e,
    p.closed.part p.target (p.arrow.1.2 _ md).1 r,
    (scaleCodes.rank a v₁).image u e om, (hasDiagonal.rank a v₁).image e t u om,
    (segmentTower.shift e t u om).mp (segmentTower.rank a v₁)⟩

end IU13B2.Dyadic.InternalTree.Loom
