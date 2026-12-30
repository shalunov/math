import B2UpperRowsStage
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


theorem localMove.largeStep (a : localMove V δ W H κ ℓ θ R Y j (V.app W σ))
    (o : Inaccessible V σ) (d : V.mem σ δ) (b : V.mem ℓ σ)
    (l : Inaccessible V ℓ) (h : ampleCarrier V δ W X) (t : stageTower V X) :
    ∃ T i L q, subtreeCarrier V X T i κ ℓ a.I a.K a.Z a.V₀ a.E₁ a.E₂ L q ∧
      returnCut V (V.app W σ) κ ℓ i a.I a.K a.E₁ a.E₂ L q a.T a.f a.W₀ a.q ∧
      cutStep V X X T i ℓ (fun _ => True) := by
  obtain ⟨H',v⟩ := h.base.restrict h.large.1.1 d
  have e := h.base.agree v h.large.1.1 (below_top d) (at_top _ _)
  have r := a.calibration o v e b
  have k := (a.subtreeLow o v e b).crit
  have w := a.issuer.ellδ
  obtain ⟨T,i,L,q,c,g⟩ := r.liftRows o v e h w d k
  have f := h.contains _ (column_level h.base d)
  have m := (c.arrow.1.2 _ f).1
  rw [← g.image] at m
  have z := a.raisedLevel o v e b l t c m
  have n := r.rank h.large h.base w (column_level h.base d)
  exact ⟨T,i,L,q,c,g,κ,σ,_,_,_,_,_,_,_,_,_,_,_,_,_,_,c,g,r.bridge,f,
    h.contains _ (h.base.ordinals h.large.1.1 (at_top _ _) _ d),
    stageLevel.inLarger h.large h.base d h.contains,o.1.1,widthGuard.down o _,
    o.1.1.1 _ b _ a.issuer.kell,trivial,h.contains _ a.small,
    h.contains _ (n _ (by simp [lowData])),c.owns.width,c.owns.unary.output,l.1.1,
    widthGuard.down l _,h.contains _ (column_level h.base w),
    stageLevel.inLarger h.large h.base w h.contains,z.1,z.2⟩

end IU13B2.Dyadic.InternalTree.Loom
