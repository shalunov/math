import B2DistantRoot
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


theorem rootedAction.path
    (a : rootedAction r₀' D T i')
    (frame : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (l : Woodin V δ) (wide : ampleCarrier V δ a₀.H D)
    (tower : stageTower V D) (s : segmentTower V D V.omega) (hℓ : Inaccessible V ℓ)
    (hd : V.mem δ D) (kμ : V.mem κ μ) (ch : chartLists V D) :
    upperPath V D T i' δ a₀.H ∧ V.mem (V.app a₀.H η) T ∧ stageLevel V T η (V.app a₀.H η) := by
  have keep := a.fixesWoodin frame l wide tower hℓ hd
  obtain ⟨_,_,_,_,_,_,_,_,arr,eq,_,_,_,cut⟩ := a
  have v := a₀.levelsOk
  have o := l.1.1.1
  obtain ⟨H₁,v₁⟩ := v.restrict o frame.small
  have e₁ := v.agree v₁ o (below_top frame.small) (at_top _ _)
  have ke := frame.large.1.1.1 _ frame.before _ kμ
  have mt := (arr.arrow.1.2 _ (wide.contains _ (column_level v frame.small))).1
  rw [← cut.image] at mt
  have ex := r₀'.inaccessibleExact v₁ frame.large e₁ ke hℓ
  obtain ⟨H₂,v₂⟩ := v.restrict o r₀'.issuer.ellδ
  have cov := ex.2.2.1
  rw [v.agree v₂ o (below_top r₀'.issuer.ellδ) (at_top _ _)] at cov
  have st : V.sub (V.app H₂ ℓ) T := fun _ b => arr.target _ mt _ (cov _ b)
  have ib : V.sub r₀'.I r₀'.T := by
    intro x b
    obtain ⟨n,p,m⟩ := ((r₀'.edge.labels _).mp b).1
    exact cov _ ((innerGround.rank hℓ v₂).lists.tuple p
      (fixedMapUp (v₂.ordinals hℓ.1.1 (at_top _ _)) m.map))
  rw [eq] at ib
  have eb := r₀'.after _ (cov _ (rank_omega_mem hℓ v₂)) _ V.laws.infinity.1.1
  have cl := ch.spanClosed wide.smallRoster arr.arrow arr.target arr.span ib eb mt
    (r₀'.countablyClosed v₁ frame.large e₁ ke ex)
  rw [v.agree v₂ o (below_top r₀'.issuer.ellδ) (below_top frame.beyond)]
  exact ⟨⟨wide,arr.trans,arr.target,arr.arrow,hd,keep,tower,s,cl⟩,
    st _ (column_level v₂ frame.beyond),stageLevel.inLarger hℓ v₂ frame.beyond st⟩

end IU13B2.Dyadic.InternalTree.Loom
