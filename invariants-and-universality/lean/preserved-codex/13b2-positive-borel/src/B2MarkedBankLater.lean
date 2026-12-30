import B2MarkedBankAction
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

/-- The first issuer is already fixed. The argument may be new in T,
    including at a domain larger than the original support ℓ. -/
theorem markedLetter.testedReturn
    (letter : markedLetter G a₀ d c X τ W A₀ j K f n u v m κ p N U Z)
    (bank : bookAhead G a₀ d X τ W A₀ j i L f β P R' Z₂ Z₁ U)
    (frame : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (hit : V.atPair U μ Y) (act : rootedAction r₀' D T i')
    (l : Woodin V δ) (wide : ampleCarrier V δ a₀.H D) (tower : stageTower V D)
    (hℓ : Inaccessible V ℓ)
    (st : segmentTower V D V.omega)
    (h : V.mem δ D) (rd : V.mem R' D) (iy : V.mem Y (V.app a₀.H η))
    (z₁ : V.atPair (V.app i' R') χ z)
    (b : V.mem ℓ w) (wd : V.mem w (V.app i' δ)) (cw : V.mem χ w)
    (g : widthGuard V T V.omega w) :
    ∃ B j', cutStep V D T B j' w (fun x => V.mem x ℓ) ∧
      V.atPair (V.app j' Y) Z₂ z ∧ V.app j' δ = δ ∧
      V.sub w (V.app j' μ) ∧ V.mem (V.app j' μ) δ ∧
      ∃ a : returnData V, ∃ L' p', a.edge D (V.app a₀.H η) μ w B j' L' p' := by
  rw [act.fixesWoodin frame l wide tower hℓ h] at wd
  have o := l.1.1.1
  have a := a₀.levelsOk
  obtain ⟨σ,ws,sd,be,_⟩ := a₀.highCover l wd
  have ls := be.1.1.1 _ ws _ b
  have m := be.1.1.1 _ ls _ frame.beyond
  have x : V.mem (V.app a₀.H η) (V.app a₀.H σ) :=
    (a.2 _ (below_top sd) _).mpr ⟨_,m,fun _ h => h⟩
  obtain ⟨r,cut⟩ := r₀'.enlarge x (column_level a sd) (a.trans o (below_top sd))
  have seed := letter.testedDirectory bank frame hit act l wide tower hℓ be sd ls cut g ws
    ((ord_mem o wd).1 _ b _ frame.mounted.late) z₁ cw rd
  obtain ⟨E,B,j',L',p',edge,reading,step⟩ :=
    act.testedTransfer frame l wide tower st hℓ cut be sd ls ws g iy seed
  have fixed := step.keepsHigh wide tower wd h (fun _ e => o.1 _ r.issuer.ellδ _ e)
  exact ⟨_,_,step,reading,fixed.1,edge.1.jump,
    fixed.2 _ (o.1 _ frame.small _ frame.before),E,L',p',edge⟩

end IU13B2.Dyadic.InternalTree.Loom
