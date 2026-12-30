import B2OwnedCommon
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


theorem upperPath.commonLevel
    (p : upperPath V D T i δ W) (p' : upperPath V D X j δ W)
    (same : sharedRank V X T ℓ) (l : Inaccessible V ℓ) (ld : V.mem ℓ δ) (el : V.mem η ℓ)
    (x : widthGuard V X V.omega η) (m : V.mem A X) (u : stageLevel V X η A) :
    V.mem A T ∧ stageLevel V T η A ∧ widthGuard V T V.omega η := by
  have d : V.mem δ T := p.fixed ▸ (p.arrow.1.2 _ p.height).1
  have e : V.mem δ X := p'.fixed ▸ (p'.arrow.1.2 _ p'.height).1
  have mt := p.target _ d _ ld
  have step := same.matchLevel p.tower.1 p'.tower.2 p.tower.2 l.1.1 (p'.target _ e _ ld)
    mt (widthGuard.down l _) (widthGuard.down l _) p'.target p.target el m u
  obtain ⟨C,c₁,_,_,c₂⟩ := same
  exact ⟨step.1,step.2,c₂.reflectGuard l.1.1 p.target mt
    (fun _ h => ⟨_,inaccessible_no_last_rank l _ h,at_top _ _⟩) el (ord_mem l.1.1 el)
    (p'.target _ c₁) x⟩

theorem upperPath.commonIssuer
    (p : upperPath V D T i δ a₀.H) (p' : upperPath V D X j δ a₀.H)
    (l : Woodin V δ)
    (same : sharedRank V X T ℓ) (b : Inaccessible V ℓ) (ld : V.mem ℓ δ) (el : V.mem η ℓ)
    (x : widthGuard V X V.omega η) (m : V.mem A X) (u : stageLevel V X η A)
    (req : stretches V T δ V.omega μ Y Z₂ χ z)
    (me : V.mem μ η) (iy : V.mem Y A)
    (lw : V.mem ℓ w) (wd : V.mem w δ) (cw : V.mem χ w) (hw : Inaccessible V w) :
    ∃ σ, Inaccessible V σ ∧ V.mem σ δ ∧ V.mem w σ ∧
      ∃ S : returnData V, ownedIssuer V T (V.app i (V.app a₀.H σ)) A μ w S ∧
        ownedBridge V X A μ w S ∧ V.atPair (V.app S.f Y) Z₂ z := by
  obtain ⟨v,r,g⟩ := p.commonLevel p' same b ld el x m u
  obtain ⟨σ,ws,sd,a,_⟩ := a₀.highCover l wd
  obtain ⟨ρ,sr,rd,h,_⟩ := a₀.highCover l sd
  have ew := hw.1.1.1 _ lw _ el
  have es := a.1.1.1 _ ws _ ew
  have ed := l.1.1.1.1 _ wd _ ew
  obtain ⟨S,issue,read⟩ := p.issue a sd h rd sr req ws (hw.1.1.1 _ ew _ me)
    cw (widthGuard.down hw _) es g me v r iy
  have sub := p.target _ (p.level a sd).2.2.2.1
  exact ⟨σ,a,sd,ws,S,issue,issue.common p p' sub ed me hw.1.1 g x r u m,read⟩

end IU13B2.Dyadic.InternalTree.Loom
