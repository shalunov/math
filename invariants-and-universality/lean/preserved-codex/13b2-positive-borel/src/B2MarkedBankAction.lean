import B2MarkedBankDirectory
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


variable {g₀ M₀ : V.obj} {r₀' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H η)}
theorem rootedAction.testedTransfer
    (act : rootedAction r₀' X T i) (r : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (l : Woodin V δ) (u : ampleCarrier V δ a₀.H X) (s : stageTower V X)
    (st : segmentTower V X V.omega) (z : Inaccessible V ℓ)
    {t : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H σ)}
    (cut : fixedSlice t r₀') (a : Inaccessible V σ) (ed : V.mem σ δ)
    (bs : V.mem ℓ σ) (ws : V.mem w σ) (g : widthGuard V T V.omega w)
    (iy : V.mem Y (V.app a₀.H η)) (y : testedSeed V t.T μ w Y Z₂ Z₁) :
    ∃ D : returnData V, ∃ B i' L' p', D.edge X (V.app a₀.H η) μ w B i' L' p' ∧
      V.atPair (V.app i' Y) Z₂ Z₁ ∧
      cutStep V X T B i' w (fun x => V.mem x ℓ) := by
  obtain ⟨_,_,c,ct⟩ := act.restrict u s z bs ed a cut
  have v := a₀.levelsOk
  have o := l.1.1.1
  obtain ⟨H₁,v₁⟩ := v.restrict o r.small
  obtain ⟨H₂,v₂⟩ := v.restrict o ed
  obtain ⟨H₃,v₃⟩ := v.restrict o t.issuer.ellδ
  have e₁ := v.agree v₁ o (below_top r.small) (at_top _ _)
  have e₂ := v.agree v₂ o (below_top ed) (at_top _ _)
  have e₃ := v.agree v₃ o (below_top t.issuer.ellδ) (at_top _ _)
  have ex := t.inaccessibleExact v₂ a e₂ (a.1.1.1 _ bs _ t.issuer.kell) z
  have b : scaleCodes V (V.app a₀.H σ) := e₂.symm ▸ scaleCodes.rank a v₂
  have k : hasDiagonal V (V.app a₀.H σ) := e₂.symm ▸ hasDiagonal.rank a v₂
  have m : V.mem (V.app a₀.H η) t.T := ex.2.2.1 _ ((v.2 _ (below_top t.issuer.ellδ) _).mpr ⟨_,r.beyond,fun _ h => h⟩)
  obtain ⟨D,_,_,_,_,form,rank,hit⟩ := y.form iy r.large v₁ e₁ a v₂ e₂ r.before ws m cut.inside
    (b.image t.after t.step cut.inside) (k.image t.step t.before t.after cut.inside)
  have sg : segmentTower V (V.app a₀.H σ) V.omega := e₂.symm ▸ segmentTower.rank a v₂
  have q := (segmentTower.shift t.step t.before t.after
    (v.ordinals o (below_top ed) _ a.2.1)).mp sg
  have cov := ex.2.2.1
  rw [e₃] at cov
  have h : stageLevel V t.T η (V.app a₀.H η) := by
    rw [v.agree v₃ o (below_top t.issuer.ellδ) (below_top r.beyond)]
    exact stageLevel.inLarger z v₃ r.beyond cov
  obtain ⟨B,i',L',p',edge,step⟩ := form.action rank u s st c ct a ed r.large r.small r.beyond r.before (o.1 _ ed _ ws) g m
    (cov _ (v₃.ordinals z.1.1 (at_top _ _) _ r.beyond)) h q
  exact ⟨D,B,i',L',p',edge,by rwa [← edge.2.restriction _ iy],step⟩

end IU13B2.Dyadic.InternalTree.Loom
