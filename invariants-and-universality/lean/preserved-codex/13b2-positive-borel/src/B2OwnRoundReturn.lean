import B2OwnRoundData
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


theorem roundData.issueBack (a : roundData G a₀ D κ c Z₂ q Z₀ G₁ W₁ Z₁ d X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q)
    (p : storedCut V D T i δ a₀.H κ ρ) (p' : storedCut V D X j δ a₀.H κ ρ)
    (same : sharedRank V X T ℓ) (b : Inaccessible V ℓ) (ld : V.mem ℓ δ)
    (place : letterSpace V X μ N m ℓ) (low : V.mem ρ μ)
    (tag : m = V.ordered μ (V.ordered y N)) (hit : V.atPair N q Z₀)
    (act : V.atPair (V.app i K) (V.ordered f₁ m) (V.app i j₁)) :
    ∃ w ν Y B f k, V.mem ℓ ν ∧ V.mem ν w ∧ V.mem w δ ∧ Inaccessible V w ∧
      oddRecord V T i L j₁ f₁ ν Y W₁ Z₁ w ∧
      widthStep V X T B f w (fun η => V.mem η ℓ) ∧ sharedRank V T B w ∧
      (∀ x, V.mem x μ → V.app f x = x) ∧ V.sub w (V.app f μ) ∧
      storedCut V D B k δ a₀.H κ ρ ∧
      (∀ x, V.mem x D → V.app k x = V.app f (V.app j x)) ∧
      V.atPair (V.app k Q) (V.app f m) (V.ordered ν Y) := by
  obtain ⟨η,A,el,me,he,ax,u,iy,mr⟩ := place
  have l := a.large
  have s := a.codes
  have md := l.1.1.1.1 _ ld _ (b.1.1.1 _ el _ me)
  have km := (ord_mem l.1.1.1 md).1 _ low _ p.below
  obtain ⟨ν,Y,χ,z,ln,_,_,cd,reply,saved,cell,req⟩ :=
    p.pickReply s.large a.book l a.length s.lower s.returnTest s.lowerArgs s.upper
      s.forwardTest s.upperArgs s.lowerSmall s.upperSmall s.lowerMap s.upperMap
      a.tags a.rows a.j tag md km hit act ld
  obtain ⟨w,lw,cw,nw,wd,hw,room⟩ := p.path.reserveLetter l cell.1 cell.space cd ld
  obtain ⟨B,f,k,out⟩ := storedCut.returnToEven (r:=fun z => V.mem z ℓ)
    p.path p' a.charts l same b ld el (widthGuard.down he X) ax u req me iy lw wd cw hw
    el s.large low s.lower a.reply a.book tag mr cell
  exact ⟨w,ν,Y,B,f,k,ln,nw,wd,hw,⟨reply,saved,room⟩,out⟩

end IU13B2.Dyadic.InternalTree.Loom
