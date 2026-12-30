import B2DistantClosed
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


/-- A restriction of the original root to the current large carrier.
No relation to the earlier issuer's embedding is imposed. -/
structure upperPath (V : ZFCModel.{0}) (D T i δ W : V.obj) : Prop where
  root : ampleCarrier V δ W D
  source : V.isTrans D
  target : V.isTrans T
  arrow : Elementary V D T i
  height : V.mem δ D
  fixed : V.app i δ = δ
  levelsIn : stageTower V D
  segments : segmentTower V D V.omega
  closed : omegaRosterClosed V T

theorem upperPath.tower (p : upperPath V D T i δ W) :
    stageTower V T ∧ segmentTower V T V.omega := by
  have om := p.source _ p.height _ p.root.large.2.1
  exact ⟨(stageTower.shift p.arrow p.source p.target om).mp p.levelsIn,
    (segmentTower.shift p.arrow p.source p.target om).mp p.segments⟩

theorem upperPath.level (p : upperPath V D T i δ W)
    (a : Inaccessible V σ) (sd : V.mem σ δ) :
    V.mem (V.app i σ) δ ∧ widthGuard V T V.omega (V.app i σ) ∧
    V.sub σ (V.app i σ) ∧ V.mem (V.app i (V.app W σ)) T ∧
    stageLevel V T (V.app i σ) (V.app i (V.app W σ)) := by
  have h := p.height
  have v := p.root.base
  have d := p.source _ h _ sd
  have md := p.root.contains _ (column_level v sd)
  have t := (p.arrow.mem_iff d h).mpr sd
  rw [p.fixed] at t
  have m := innerEmbedding.ofFull p.arrow p.source p.target
  have od := p.source _ h _ p.root.large.2.1
  have g := (m.read (widthGuard.ticket V 0 1) (push V.omega (V.env σ))
    (by rintro (_|n); exact od; exact d)).mp (widthGuard.down a D)
  change widthGuard V T (V.app i V.omega) (V.app i σ) at g
  rw [(actual_selected_omega_fixed p.arrow p.source p.target od).1] at g
  exact ⟨t,g,p.arrow.ordinal_sub_image p.source p.target d a.1.1,(p.arrow.1.2 _ md).1,
    (stageLevel.image p.arrow p.source p.target d md).mp
      (stageLevel.inLarger p.root.large v sd p.root.contains)⟩

end IU13B2.Dyadic.InternalTree.Loom
