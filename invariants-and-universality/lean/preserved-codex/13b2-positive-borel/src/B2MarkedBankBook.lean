import B2MarkedBankForm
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

theorem markedLetter.readWindow
    (letter : markedLetter G a₀ d c X τ W A₀ j K f n u v m κ p N U Z)
    (bank : bookAhead G a₀ d X τ W A₀ j i L f β P R' Z₂ Z₁ U)
    (frame : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (hit : V.atPair U μ Y)
    (l : Woodin V δ)
    (hℓ : Inaccessible V ℓ)
    (b : Inaccessible V ρ) (rd : V.mem ρ δ) (sd : V.mem σ δ)
    (ls : V.mem ℓ σ) (sr : V.mem σ ρ)
    (q : windowOn V U (V.app a₀.H σ) U') (u' : V.mem U' (V.app a₀.H ρ)) :
    V.atPair (V.app r'.f U') μ Y := by
  have sm : V.sub U (V.app a₀.H δ) := fun _ x => bank.bank.1 _ ((bank.filter _).mp x).1
  obtain ⟨_,_,_,_,_,_,_,t,_,_,tag,tw,mark,law⟩ := letter.mark
  have o := l.1.1.1
  have ks := (ord_mem o sd).1 _ ls _ r'.issuer.kell
  obtain ⟨H₁,h⟩ := a₀.levelsOk.restrict o rd
  have x : V.mem (V.app a₀.H σ) (V.app a₀.H ρ) :=
    (a₀.levelsOk.2 _ (below_top rd) _).mpr ⟨σ,sr,fun _ y => y⟩
  exact r'.window h b (a₀.levelsOk.agree h o (below_top rd) (at_top _ _)) (b.1.1.1 _ sr _ ks)
    hℓ q x u' tag.small sm ((ord_mem o law.1).1 _ law.2.1 _ tw) mark ks sd frame.mounted.code hit

end IU13B2.Dyadic.InternalTree.Loom
