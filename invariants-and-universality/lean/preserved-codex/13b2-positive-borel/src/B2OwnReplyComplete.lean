import B2OwnReplyChoose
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



variable {B' X₁ j₁ i₁ f₁ : V.obj}

/-- On a realized tagged word on the odd path, produce the original shifted
legal reply on the outgoing even path and keep the odd occurrence for later turns. -/
theorem storedCut.evenAnswer {r : V.obj → Prop}
    (p : storedCut V D T i δ a₀.H κ ρ) (p' : storedCut V D X j δ a₀.H κ ρ)
    (c : chartLists V D) (l : Woodin V δ)
    (same : sharedRank V X T ℓ) (b : Inaccessible V ℓ) (ld : V.mem ℓ δ) (el : V.mem η ℓ)
    (x : widthGuard V X V.omega η) (ax : V.mem A X) (u : stageLevel V X η A)
    (me : V.mem μ η) (iy : V.mem N A)
    (ok : r η) (s : Inaccessible V κ) (low : V.mem ρ μ)
    (sym : lowerSymbol G Z₂) (qd : V.mem Q D)
    (book : firstBook G a₀ X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q)
    (tag : m = V.ordered μ (V.ordered y N)) (mr : V.mem m A)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (b₁ : lowerBendCode G q) (a₁ : bendArgs V Z₀ Z₂)
    (test : fullSymbol G G₁) (b₂ : bendSymbol G W₁) (a₂ : bendArgs V Z₁ G₁)
    (low₀ : V.mem Z₀ (V.app a₀.H κ)) (low₁ : V.mem Z₁ (V.app a₀.H κ))
    (map₀ : V.Map Z₀ V.omega (V.app a₀.H κ)) (map₁ : V.Map Z₁ V.omega (V.app a₀.H κ))
    (kd : V.mem K D) (ld₁ : V.mem L D) (jd : V.mem j₁ D)
    (hit : V.atPair N q Z₀) (act : V.atPair (V.app i K) (V.ordered f₁ m) (V.app i j₁)) :
    ∃ w ν Y B f k, V.mem ℓ ν ∧ V.mem ν w ∧ V.mem w δ ∧ Inaccessible V w ∧
      V.atPair (V.app i L) (V.ordered f₁ (V.ordered ν Y)) (V.app i j₁) ∧ V.atPair Y W₁ Z₁ ∧
      widthStep V X T B f w r ∧ sharedRank V T B w ∧
      (∀ x, V.mem x μ → V.app f x = x) ∧ V.sub w (V.app f μ) ∧
      storedCut V D B k δ a₀.H κ ρ ∧
      (∀ x, V.mem x D → V.app k x = V.app f (V.app j x)) ∧
      V.atPair (V.app k Q) (V.app f m) (V.ordered ν Y) := by
  have md := l.1.1.1.1 _ ld _ (b.1.1.1 _ el _ me)
  have km := (ord_mem l.1.1.1 md).1 _ low _ p.below
  obtain ⟨ν,Y,χ,z,ln,_,nd,cd,reply,saved,cell,req⟩ :=
    p.pickReply s book l d₀ sym b₁ a₁ test b₂ a₂ low₀ low₁ map₀ map₁ kd ld₁ jd tag md km hit act ld
  obtain ⟨w,cw,wd,hw,_⟩ := a₀.highCover l cd
  have nw := hw.1.1.1 _ cw _ cell.1.1
  have lw := hw.1.1.1 _ nw _ ln
  obtain ⟨B,f,k,out⟩ := storedCut.returnToEven p.path p' c l same b ld el x ax u req me iy lw wd cw hw
    ok s low sym qd book tag mr cell
  exact ⟨w,ν,Y,B,f,k,ln,nw,wd,hw,reply,saved,out⟩


end IU13B2.Dyadic.InternalTree.Loom
