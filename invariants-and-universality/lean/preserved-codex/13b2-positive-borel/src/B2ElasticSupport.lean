import B2ElasticAction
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


theorem rootedAction.initialSegment
    (a : rootedAction r₀' D T i')
    (frame : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (l : Woodin V δ) (wide : ampleCarrier V δ a₀.H D) (hℓ : Inaccessible V ℓ)
    (kμ : V.mem κ μ) :
    V.mem V.omega T ∧ V.mem (V.app a₀.H μ) T ∧ stageLevel V T μ (V.app a₀.H μ) := by
  obtain ⟨_,_,_,_,_,_,_,_,arr,_,_,_,_,cut⟩ := a
  have v := a₀.levelsOk
  have o := l.1.1.1
  obtain ⟨H₁,v₁⟩ := v.restrict o frame.small
  have e₁ := v.agree v₁ o (below_top frame.small) (at_top _ _)
  have ke := frame.large.1.1.1 _ frame.before _ kμ
  have mt := (arr.arrow.1.2 _ (wide.contains _ (column_level v frame.small))).1
  rw [← cut.image] at mt
  have s : V.sub (V.app a₀.H ℓ) T := fun x h =>
    arr.target _ mt _ ((r₀'.inaccessibleExact v₁ frame.large e₁ ke hℓ).2.2.1 _ h)
  obtain ⟨H₂,v₂⟩ := v.restrict o r₀'.issuer.ellδ
  rw [v.agree v₂ o (below_top r₀'.issuer.ellδ) (at_top _ _)] at s
  rw [v.agree v₂ o (below_top r₀'.issuer.ellδ) (below_top frame.mounted.late)]
  exact ⟨s _ (rank_omega_mem hℓ v₂), s _ (column_level v₂ frame.mounted.late),
    stageLevel.inLarger hℓ v₂ frame.mounted.late s⟩

end IU13B2.Dyadic.InternalTree.Loom
