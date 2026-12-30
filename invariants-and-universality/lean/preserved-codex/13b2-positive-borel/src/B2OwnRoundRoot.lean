import B2OwnRoundChild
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


variable {X₁ j₁ i₁ B' f₁ p₂ k₂ n₂ u₂ v₂ N₂ m₂ : V.obj}

variable {X₂ W₂ T₂ E₂ f₂ j₂ k₃ f₃ μ₃ Y₃ w₃ : V.obj}
variable {Y₄ μ₄ k₄ B₄ f₄ ℓ₄ : V.obj}

theorem roundData.root (a : roundData G a₀ D κ c Z₂ q Z₀ G₁ W₁ Z₁ d X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q)
    (p : storedCut V D T i δ a₀.H κ ρ)
    (bound : V.mem θ μ) (md : V.mem μ δ) (low : V.mem ρ μ)
    (tag : m = V.ordered μ (V.ordered y N)) (hit : V.atPair N q Z₀)
    (act : V.atPair (V.app i K) (V.ordered V.empty m) (V.app i j₁)) :
    ∃ w ν Y B f k, V.mem θ w ∧ V.mem (V.app f μ) δ ∧
      widthStep V T T B f w (fun _ => True) ∧
      storedCut V D B k δ a₀.H κ ρ ∧
      (∀ x, V.mem x D → V.app k x = V.app f (V.app i x)) ∧
      V.atPair (V.app k Q) (V.app f m) (V.ordered ν Y) ∧
      heldReply V D B δ a₀.H κ ρ L j₁ W₁ Z₁ (V.app f μ) T i V.empty ν Y w ∧
      savesReplies V D T B δ a₀.H κ ρ L j₁ W₁ Z₁ θ f μ := by
  obtain ⟨w,ν,Y,B,f,k,_,mn,nw,wd,hw,record,step,shared,fix,jump,next,eq,legal,cover⟩ :=
    a.emptyRound p md md low tag hit act
  have mw := hw.1.1.1 _ nw _ mn
  have dt : V.mem δ T := p.path.fixed ▸ (p.path.arrow.1.2 _ p.path.height).1
  have jd := (step.keepsBySpan a.large.1 a₀.levelsOk wd dt).2 _ md
  exact ⟨w,ν,Y,B,f,k,hw.1.1.1 _ mw _ bound,jd,step,next,eq,legal,
    a.save p next p bound low mn nw wd hw record step.arrow shared fix jump
      (fun C β r h => cover C β r (hw.1.1.1 _ mw _ h)) legal⟩

end IU13B2.Dyadic.InternalTree.Loom
