import B2DistantRequest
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


theorem storedCut.transfer
    (path : storedCut V D T i' δ a₀.H κ η) (l : Woodin V δ)
    (ch : chartLists V D) (mb : V.mem μ η) (el : V.mem η ℓ) (ld : V.mem ℓ δ)
    (iy : V.mem Y (V.app a₀.H η))
    (req : stretches V T δ V.omega μ Y Z₂ χ z)
    (lw : V.mem ℓ w) (wd : V.mem w δ) (cw : V.mem χ w) (hw : Inaccessible V w) :
    ∃ S j', cutStep V D T S j' w (fun x => V.mem x ℓ) ∧
      V.atPair (V.app j' Y) Z₂ z ∧ V.app j' δ = δ ∧
      V.sub w (V.app j' μ) ∧ V.mem (V.app j' μ) δ ∧ omegaRosterClosed V S ∧
      ∃ E : returnData V, ∃ L' p', E.edge D (V.app a₀.H η) μ w S j' L' p' := by
  obtain ⟨σ,ws,sd,a,_⟩ := a₀.highCover l wd
  obtain ⟨ρ,sr,rd,b,_⟩ := a₀.highCover l sd
  have ew := hw.1.1.1 _ lw _ el
  have mw := hw.1.1.1 _ ew _ mb
  have es := a.1.1.1 _ ws _ ew
  have p₀ := path.path
  have wide := p₀.root
  obtain ⟨E,_,_,_,_,formed,r,read⟩ := p₀.produce a sd b rd sr req ws mw cw (widthGuard.down hw _)
    path.large es mb path.level path.exactLevel iy
  have v := a₀.levelsOk
  have o := l.1.1.1
  obtain ⟨H₁,v₁⟩ := v.restrict o path.small
  have e := v.agree v₁ o (below_top path.small) (at_top _ _)
  have k := v.ordinals o (below_top path.small) _ mb
  have z₁ := wide.contains _ (column_level v path.small)
  have x := stageLevel.inLarger l.1 v path.small wide.contains
  have base := formed.2.2.2.1
  obtain ⟨S,j',L',p',c',r'⟩ := lowCopy.liftRows base path.large v₁ e wide wd path.small k
  have ext : E.edge D (V.app a₀.H η) μ w S j' L' p' := ⟨c',r'⟩
  have step := p₀.splice formed r a sd path.large el es mb (widthGuard.down hw _)
    path.level path.exactLevel z₁ (p₀.source _ p₀.height _ path.small) x
    p₀.segments p₀.levelsIn k ext
  have fixed := step.keepsHigh wide p₀.levelsIn wd p₀.height (fun _ t => o.1 _ ld _ t)
  have cl := ext.countable ch wide.smallRoster z₁ (lowCopy.bridge base) formed.2.2.1
    (v.ordinals o (below_top path.small) _ path.large.2.1)
  exact ⟨S,j',step,by rwa [← ext.2.restriction _ iy],fixed.1,ext.1.jump,
    fixed.2 _ (o.1 _ path.small _ mb),cl,E,L',p',ext⟩

end IU13B2.Dyadic.InternalTree.Loom
