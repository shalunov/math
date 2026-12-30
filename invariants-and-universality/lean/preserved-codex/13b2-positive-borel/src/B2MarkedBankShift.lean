import B2MarkedBankBook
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

theorem markedLetter.movedOffers
    (letter : markedLetter G a₀ d c X τ W A₀ j K f n u v m κ p N U Z)
    (bank : bookAhead G a₀ d X τ W A₀ j i L f β P R' Z₂ Z₁ U)
    (frame : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (hit : V.atPair U μ Y)
    (l : Woodin V δ)
    (hℓ : Inaccessible V ℓ)
    (a : Inaccessible V σ) (b : Inaccessible V ρ) (sd : V.mem σ δ)
    (rd : V.mem ρ δ) (ls : V.mem ℓ σ) (sr : V.mem σ ρ)
    (r : windowOn V R' (V.app a₀.H σ) W') (rw₀ : V.mem W' (V.app a₀.H ρ))
    (g : widthGuard V r'.T V.omega w)
    (iσ : V.mem w (V.app r'.f σ)) (mw : V.mem μ w)
    (z₁ : V.atPair (V.app r'.f W') χ z) (cw : V.mem χ w) :
    testedOffer V r'.T V.omega (V.app r'.f (V.app a₀.H σ)) μ w Y Z₂ z := by
  have o := l.1.1.1
  have v₁ := a₀.levelsOk
  obtain ⟨H₂,v₂⟩ := v₁.restrict o rd
  have e₂ := v₁.agree v₂ o (below_top rd) (at_top _ _)
  have sq : V.mem (V.app a₀.H σ) (V.app a₀.H ρ) :=
    (v₁.2 _ (below_top rd) _).mpr ⟨σ,sr,fun _ y => y⟩
  obtain ⟨U',um,qu⟩ := windowOn.make v₂ (e₂ ▸ sq) U
  rw [← e₂] at um
  have moved := letter.readWindow (r':=r') bank frame hit l hℓ b rd sd ls sr qu um
  have kρ := b.1.1.1 _ (b.1.1.1 _ sr _ ls) _ r'.issuer.kell
  have m := r'.issuer.kδ
  have k := r'.issue.inaccessible
  obtain ⟨H₁,s₁⟩ := v₁.restrict o m
  have cx := s₁.trans k.1.1 (at_top _ _) _ (column_codes G k s₁) _ bank.test.1
  rw [← v₁.agree s₁ o (below_top m) (at_top _ _)] at cx
  have right := (r'.separateFix rd kρ _ cx).1
  have law := (bank.localOffers l.1 a b sd rd sr r qu).move r'.step r'.before r'.after
    sq um rw₀ (v₁.mono o (below_top rd) kρ _ cx) (v₁.ordinals o (below_top rd) _ sr)
    (v₁.ordinals o (below_top rd) _ (b.1.1.1 _ kρ _ k.2.1))
  rw [right] at law
  obtain ⟨t,cut⟩ := r'.slice sq (v₁.trans o (below_top sd))
    ⟨ℓ,v₁.ordinals o (below_top sd) _ ls⟩
  obtain ⟨H₃,v₃⟩ := v₁.restrict o sd
  have inside := t.inaccessibleExact v₃ a (v₁.agree v₃ o (below_top sd) (at_top _ _))
    (a.1.1.1 _ ls _ t.issuer.kell) hℓ
  have y := inside.2.2.1 _ (sharp_ambient_ordered_mem_fields (v₁.trans o
    (below_top t.issuer.ellδ)) frame.mounted.code).2
  rw [cut.target] at y
  exact law _ _ moved y _ iσ mw g _ _ z₁ cw

end IU13B2.Dyadic.InternalTree.Loom
