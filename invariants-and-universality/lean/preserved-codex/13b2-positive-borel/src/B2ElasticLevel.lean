import B2ElasticRequest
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


theorem rootedAction.highLevel
    (act : rootedAction r₀' D T i')
    (frame : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (l : Woodin V δ) (wide : ampleCarrier V δ a₀.H D) (tower : stageTower V D)
    (hℓ : Inaccessible V ℓ) (h : V.mem δ D)
    (a : Inaccessible V σ) (sd : V.mem σ δ) (ls : V.mem ℓ σ)
    (cut : fixedSlice t' r₀') :
    V.mem (V.app i' σ) δ ∧ widthGuard V T V.omega (V.app i' σ) ∧
      V.sub σ (V.app i' σ) ∧ V.mem t'.T T ∧ stageLevel V T (V.app i' σ) t'.T ∧ V.mem Y t'.T := by
  have o := l.1.1.1
  have v := a₀.levelsOk
  obtain ⟨_,_,arr,ct⟩ := act.restrict wide tower hℓ ls sd a cut
  have sd₁ := arr.trans _ h _ sd
  have d := (arr.arrow.mem_iff sd₁ h).mpr sd
  rw [act.fixesWoodin frame l wide tower hℓ h] at d
  have md := wide.contains _ (column_level v sd)
  have sub := (arr.arrow.1.2 _ md).1
  have level := (stageLevel.image arr.arrow arr.trans arr.target sd₁ md).mp
    (stageLevel.inLarger l.1 v sd wide.contains)
  rw [← ct.image] at sub level
  obtain ⟨H₁,v₁⟩ := v.restrict o sd
  have eq := v.agree v₁ o (below_top sd) (at_top _ _)
  have e := t'.inaccessibleExact v₁ a eq (a.1.1.1 _ ls _ t'.issuer.kell) hℓ
  have y := (sharp_ambient_ordered_mem_fields t'.after (e.2.2.1 _ frame.mounted.code)).2
  have om := arr.target _ sub _ (e.2.2.1 _
    ((v.agree (v.restrict o e.2.1).choose_spec o (below_top e.2.1) (at_top _ _)).symm ▸
      rank_omega_mem hℓ (v.restrict o e.2.1).choose_spec))
  have od := wide.contains _ (rank_omega_mem l.1 v)
  have m := innerEmbedding.ofFull arr.arrow arr.trans arr.target
  have g := (m.read (widthGuard.ticket V 0 1) (push V.omega (V.env σ))
    (by rintro (_|n); exact od; exact sd₁)).mp (widthGuard.down a D)
  change widthGuard V T (V.app i' V.omega) (V.app i' σ) at g
  rw [m.sameOmega od om] at g
  exact ⟨d,g,arr.arrow.ordinal_sub_image arr.trans arr.target sd₁ a.1.1,sub,level,y⟩

end IU13B2.Dyadic.InternalTree.Loom
