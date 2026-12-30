import B2OwnAgreeActual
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



theorem returnCut.localSegment (c : returnCut V A k w i I K E F W q B f L j)
    (e : Elementary V X T i) (x : V.isTrans X) (t : V.isTrans T)
    (a : V.mem A X) (m : V.mem η X) (o : V.Ordinal η) (y : V.mem V.omega η)
    (h : stageRegular V X η) (l : stageLevel V X η A) :
    V.mem (V.app i η) T ∧ V.Ordinal (V.app i η) ∧ V.mem V.omega (V.app i η) ∧
      stageRegular V T (V.app i η) ∧ V.mem B T ∧ stageLevel V T (V.app i η) B := by
  rw [c.image]
  exact ⟨(e.1.2 _ m).1,e.map_ordinal t m o,e.ordinal_sub_image x t m o _ y,
    (stageRegular.shift e x t m).mp h,(e.1.2 _ a).1,(stageLevel.image e x t m a).mp l⟩

theorem upperPath.raiseLevel (p : upperPath V D T i δ W)
    (a : Inaccessible V σ) (sd : V.mem σ δ) (ws : V.mem w σ)
    (o : V.Ordinal w) (h : sharedRank V (V.app i (V.app W σ)) X w) :
    sharedRank V T X w := by
  obtain ⟨C,qx,ux,r,h⟩ := h
  have y := p.source _ p.height _ sd
  obtain ⟨_,g,b,v,s⟩ := p.level a sd
  have z := (p.arrow.1.2 _ y).1
  have l := p.arrow.map_ordinal p.target y a.1.1
  have w₁ := b _ ws
  have w₂ := s.ordinalSub l p.target z _ w₁
  obtain ⟨A,at₁,j₀,_⟩ := p.tower.1 _ (p.target _ z _ w₁) o
  obtain ⟨e,u⟩ := p.tower.2 _ z l g.1 g.regular _ v s
  obtain ⟨t,j⟩ := (u _ w₂ o).2 _ at₁ j₀
  have a' := e.unique w₂ o qx r t j
  subst C
  exact ⟨_,at₁,ux,j₀,h⟩


end IU13B2.Dyadic.InternalTree.Loom
