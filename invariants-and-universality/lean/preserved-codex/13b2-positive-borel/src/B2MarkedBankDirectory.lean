import B2MarkedBankShift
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

theorem markedLetter.testedDirectory
    (letter : markedLetter G a₀ d c X τ W A₀ j K f n u v m κ p N U Z)
    (bank : bookAhead G a₀ d X τ W A₀ j i L f β P R' Z₂ Z₁ U)
    (frame : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (hit : V.atPair U μ Y) (act : rootedAction r₀' D T i')
    (l : Woodin V δ) (wide : ampleCarrier V δ a₀.H D) (tower : stageTower V D)
    (hℓ : Inaccessible V ℓ)
    (a : Inaccessible V σ) (sd : V.mem σ δ) (ls : V.mem ℓ σ)
    (cut : fixedSlice t' r₀') (g : widthGuard V T V.omega w)
    (ws : V.mem w σ) (mw : V.mem μ w)
    (z₁ : V.atPair (V.app i' R') χ z) (cw : V.mem χ w)
    (rd₀ : V.mem R' D) :
    testedSeed V t'.T μ w Y Z₂ z := by
  have o := l.1.1.1
  have v₁ := a₀.levelsOk
  obtain ⟨ρ,sr,rd,b,_⟩ := a₀.highCover l sd
  obtain ⟨H₂,v₂⟩ := v₁.restrict o rd
  have e₂ := v₁.agree v₂ o (below_top rd) (at_top _ _)
  have sq : V.mem (V.app a₀.H σ) (V.app a₀.H ρ) :=
    (v₁.2 _ (below_top rd) _).mpr ⟨σ,sr,fun _ y => y⟩
  obtain ⟨r,t⟩ := t'.enlarge sq (column_level v₁ rd) (v₁.trans o (below_top rd))
  have lr := b.1.1.1 _ sr _ ls
  have kr := b.1.1.1 _ lr _ r.issuer.kell
  obtain ⟨_,_,arr,ct⟩ := act.restrict wide tower hℓ lr rd b (t.chain cut)
  have sub := (arr.arrow.1.2 _ (wide.contains _ (column_level v₁ rd))).1
  rw [← ct.image] at sub
  obtain ⟨W',rw₀,q⟩ := windowOn.make v₂ (e₂ ▸ sq) R'
  rw [← e₂] at rw₀
  have ss := v₁.ordinals o (below_top rd) _ sr
  have iσ := r.step.ordinal_sub_image r.before r.after ss a.1.1 _ ws
  have iw := bank.windowTest l.1 a sd q arr.arrow arr.trans arr.target rd₀
    (wide.contains _ (column_level v₁ rd) |> fun d₁ => arr.trans _ d₁ _ rw₀)
    (arr.trans _ (wide.contains _ (column_level v₁ rd)) _ ss) z₁
    (by rw [← ct.restriction _ ss]
        exact r.step.ordinal_sub_image r.before r.after ss a.1.1 _ (a.1.1.1 _ ws _ cw))
  rw [← ct.restriction _ rw₀] at iw
  have ans := letter.movedOffers bank frame hit l hℓ a b sd rd ls sr q rw₀
    (g.narrow (arr.target _ sub)) iσ mw iw cw
  obtain ⟨H₁,s₁⟩ := v₁.restrict o sd
  have base : chartBase V (V.app a₀.H σ) :=
    (v₁.agree s₁ o (below_top sd) (at_top _ _)).symm ▸ chartBase.rank a s₁
  have big : chartBase V (V.app a₀.H ρ) := e₂.symm ▸ chartBase.rank b v₂
  have cl := base.lists t'.before t'.after t'.step
  rw [t.target] at cl ⊢
  exact ans.seed (big.lists r.before r.after r.step) cl
    (r.step.1.2 _ sq).1 (r.countablyClosed v₂ b e₂ kr (r.inaccessibleExact v₂ b e₂ kr hℓ))

end IU13B2.Dyadic.InternalTree.Loom
