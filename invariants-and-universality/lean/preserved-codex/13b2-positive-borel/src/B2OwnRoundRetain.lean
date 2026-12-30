import B2OwnRoundIdentify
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



theorem sharedRank.kept (r : sharedRank V T X ℓ)
    (p : upperPath V D T i δ W) (u : upperPath V D X k δ W)
    (e : Elementary V T X f) (o : V.Ordinal ℓ) (l : V.mem ℓ δ)
    (fix : ∀ i, V.mem i (V.succ ℓ) → V.app f i = i) :
    ∃ A, V.mem A T ∧ V.mem A X ∧ stageLevel V T ℓ A ∧ stageLevel V X ℓ A ∧
      ∀ y, V.mem y A → V.app f y = y := by
  obtain ⟨A,t,x,v,s⟩ := r
  have dt : V.mem δ T := p.fixed ▸ (p.arrow.1.2 _ p.height).1
  have dx : V.mem δ X := u.fixed ▸ (u.arrow.1.2 _ u.height).1
  have et := p.target _ dt _ l
  have z := (stageLevel.image e p.target u.target et t).mp v
  rw [fix _ (at_top _ _)] at z
  have top := u.tower.1.unique (u.target _ dx _ l) o (e.1.2 _ t).1 z x s
  obtain ⟨C,_,_,tr,same,_⟩ := p.tower.1 _ et o
  have a : V.isTrans A := (same A t v).symm ▸ tr
  exact ⟨A,t,x,v,s,v.fixedCommon p.target u.target t a e et o top fix⟩

theorem letterSpace.belowWidth (r : letterSpace V T μ N Z ℓ)
    (p : upperPath V D T i δ W) (o : V.Ordinal ℓ) (l : V.mem ℓ δ)
    (e : V.mem A T) (v : stageLevel V T ℓ A) :
    V.mem μ ℓ ∧ V.mem N A ∧ V.mem Z A := by
  obtain ⟨η,C,el,me,_,ct,s,n,z⟩ := r
  have dt : V.mem δ T := p.fixed ▸ (p.arrow.1.2 _ p.height).1
  obtain ⟨B,_,_,tr,same,y⟩ := p.tower.1 _ (p.target _ dt _ l) o
  rw [same A e v]
  exact ⟨o.1 _ el _ me,tr _ (y _ el C ct s) _ n,tr _ (y _ el C ct s) _ z⟩

end IU13B2.Dyadic.InternalTree.Loom
