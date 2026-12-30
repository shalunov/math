import B2DistantPosition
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


variable {g₀ M₀ h₀ Z₃ : V.obj}
variable {r₀' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H η)}
variable {t' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H σ)}
variable {r' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H ρ)}



theorem storedCut.low (p : storedCut V D T i δ W κ η) (k : Inaccessible V κ) :
    ∀ x, V.mem x (V.app W κ) → V.app i x = x := by
  have r := p.path
  have v := r.root.base
  have o := r.root.large.1.1
  obtain ⟨H₁,v₁⟩ := v.restrict o p.small
  have m := r.root.contains _ (column_level v p.small)
  rw [v.agree v₁ o (below_top p.small) (at_top _ _)] at m
  obtain ⟨j,a,t⟩ := fixedRestrict r.arrow r.source r.target m
  have tr := r.arrow.transitive r.source r.target m (v₁.trans p.large.1.1 (at_top _ _))
  have f := rankPointFixed v₁ p.large.1.1 k p.below a tr (by
    intro x u
    exact (t _ (v₁.ordinals p.large.1.1 (at_top _ _) _ (p.large.1.1.1 _ p.below _ u))).trans
      (p.fixed _ u))
  rw [v.agree v₁ o (below_top p.small) (below_top p.below)]
  exact fun _ y => (t _ (v₁.mono p.large.1.1 (at_top _ _) p.below _ y)).symm.trans (f _ y)

theorem rootedAction.store
    (a : rootedAction r₀' D T i')
    (frame : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (l : Woodin V δ) (wide : ampleCarrier V δ a₀.H D)
    (tower : stageTower V D) (s : segmentTower V D V.omega) (hℓ : Inaccessible V ℓ)
    (hd : V.mem δ D) (kμ : V.mem κ μ) (ch : chartLists V D) :
    storedCut V D T i' δ a₀.H κ η := by
  obtain ⟨p,t,u⟩ := a.path frame l wide tower s hℓ hd kμ ch
  obtain ⟨_,_,_,_,_,_,_,_,arr,_⟩ := a
  exact ⟨p,frame.large,frame.small,frame.large.1.1.1 _ frame.before _ kμ,t,u,arr.fixes⟩

end IU13B2.Dyadic.InternalTree.Loom
