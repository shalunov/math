import B2ElasticOpen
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


theorem bendsAt.supply
    (bend : bendsAt V B (sharpTag V) α X δ μ V.omega c)
    (read : ∀ y, V.Map y V.omega (V.app H μ) →
      (V.atPair Y c y ↔ rawNext V B (sharpTag V) α X δ y))
    (l : Inaccessible V δ) (s : levels V δ H) (u₀ : V.sub (V.app H δ) B)
    (cm : V.Map z V.omega (V.app H χ)) (good : rawNext V B (sharpTag V) α X δ z)
    (a : Inaccessible V σ) (b : Inaccessible V ρ)
    (rd : V.mem ρ δ) (sr : V.mem σ ρ) (hw : Inaccessible V w)
    (ws : V.mem w σ) (mw : V.mem μ w) (cw : V.mem χ w)
    (small : V.mem Y (V.app H σ)) :
    testedOffer V (V.app H ρ) V.omega (V.app H σ) μ w Y c z := by
  have sd := l.1.1.1 _ rd _ sr
  have wd := l.1.1.1 _ sd _ ws
  have md := l.1.1.1 _ wd _ mw
  have cd := l.1.1.1 _ wd _ cw
  have col {k} (t : V.mem k δ) := u₀ _ (column_level s t)
  have lv {k} (t : V.mem k δ) := stageLevel.inLarger l s t u₀
  have sz := u₀ _ (rank_map_mem l s (rank_omega_mem l s) (column_level s cd) cm)
  exact bend σ sd (widthGuard.down a _) ρ rd sr (widthGuard.down b _) w ws mw
    (widthGuard.down hw _) χ cw _ (col sd) (lv sd) _ (col rd) (lv rd)
    _ (col md) (lv md) _ (col cd) (lv cd) z sz cm good Y small
    (fun _ _ m => (read _ m).mpr)

end IU13B2.Dyadic.InternalTree.Loom
