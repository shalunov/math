import B2DistantSplice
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


theorem upperPath.produce (path : upperPath V D T i δ W)
    (a : Inaccessible V σ) (sd : V.mem σ δ)
    (b : Inaccessible V ρ) (rd : V.mem ρ δ) (sr : V.mem σ ρ)
    (req : stretches V T δ V.omega μ Y Z₂ χ z)
    (ws : V.mem w σ) (mw : V.mem μ w) (cw : V.mem χ w) (gw : widthGuard V T V.omega w)
    (h : Inaccessible V η) (es : V.mem η σ) (me : V.mem μ η)
    (mt : V.mem (V.app W η) T) (lev : stageLevel V T η (V.app W η))
    (iy : V.mem Y (V.app W η)) :
    ∃ S : returnData V, ∃ B j L p, S.formed (V.app i (V.app W σ)) (V.app W η)
      (V.app W σ) μ w B j L p ∧ sharedRank V (V.app i (V.app W σ)) B w ∧
      V.atPair (V.app S.f Y) Z₂ z := by
  have v := path.root.base
  have o := path.root.large.1.1
  obtain ⟨H₁,v₁⟩ := v.restrict o (o.1 _ sd _ es)
  obtain ⟨H₂,v₂⟩ := v.restrict o sd
  have e₁ := v.agree v₁ o (below_top (o.1 _ sd _ es)) (at_top _ _)
  have e₂ := v.agree v₂ o (below_top sd) (at_top _ _)
  have m := (path.lower a sd es mt lev).1
  have tr := path.arrow.transitive path.source path.target
    (path.root.contains _ (column_level v sd)) (v.trans o (below_top sd))
  have seed := path.localSeed a sd b rd sr req ws mw cw gw (tr _ m _ iy)
  obtain ⟨_,_,t,u,_⟩ := path.window a sd
  exact seed.form iy h v₁ e₁ a v₂ e₂ me ws m
    ((v.2 _ (below_top sd) _).mpr ⟨_,es,fun _ q => q⟩) t u

end IU13B2.Dyadic.InternalTree.Loom
