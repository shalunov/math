import B2OwnReplyWidths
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


theorem enduringTests.lowerInside
    (e : enduringTests V δ a₀.H (V.app W τ) T X c R)
    (o : Inaccessible V δ) (s : Inaccessible V σ) (y : V.mem σ δ)
    (x : V.mem χ σ) (g : V.atPair R χ z) :
    V.mem (V.ordered χ z) (V.app a₀.H σ) := by
  have m := ((e.2 _ _).mp g).2.2.1
  obtain ⟨H₁,v₁⟩ := a₀.levelsOk.restrict o.1.1 y
  rw [a₀.levelsOk.agree v₁ o.1.1 (below_top y) (below_top x)] at m
  rw [a₀.levelsOk.agree v₁ o.1.1 (below_top y) (at_top _ _)]
  exact rank_limit_closed_ordered v₁ s.1.1 (inaccessible_no_last_rank s)
    (v₁.ordinals s.1.1 (at_top _ _) _ x)
    (rank_map_mem s v₁ (rank_omega_mem s v₁) (column_level v₁ x) m)


theorem enduringTests.lowerTape
    (save : enduringTests V δ a₀.H (V.app W τ) T X c R)
    (l : Inaccessible V δ) (a : Inaccessible V σ) (b : Inaccessible V ρ)
    (sd : V.mem σ δ) (rd : V.mem ρ δ) (sr : V.mem σ ρ)
    (law : lawfulWidth V V.omega δ Z μ)
    (cs : V.mem c G.C) (sub : V.sub Z (V.app a₀.H δ))
    (tw : V.mem i V.omega) (mark : ∀ x, V.atPair Z i x ↔ V.mem x R)
    (low : ∀ α z, V.mem α μ → V.atPair R α z → V.atPair Y c z) (m : V.mem Y (V.app a₀.H σ))
    (w₀ : V.mem w σ) (mw : V.mem μ w)
    (width : widthGuard V (V.app a₀.H ρ) V.omega w)
    (t : V.atPair R χ z) (cw : V.mem χ w) :
    testedOffer V (V.app a₀.H ρ) V.omega (V.app a₀.H σ) μ w Y c z := by
  have v₀ := a₀.levelsOk
  have o := l.1.1
  obtain ⟨H₁,v₁⟩ := v₀.restrict o sd
  obtain ⟨H₂,v₂⟩ := v₀.restrict o rd
  have e₁ := v₀.agree v₁ o (below_top sd) (at_top _ _)
  have e₂ := v₀.agree v₂ o (below_top rd) (at_top _ _)
  have wd := o.1 _ sd _ w₀
  have ms := a.1.1.1 _ w₀ _ mw
  have small : V.mem (V.app a₀.H σ) (V.app a₀.H ρ) :=
    (v₀.2 _ (below_top rd) _).mpr ⟨σ,sr,fun _ h => h⟩
  have g := widthGuard.up b v₂ (ord_mem a.1.1 w₀)
    (v₂.ordinals b.1.1 (at_top _ _) _ (b.1.1.1 _ sr _ w₀)) (e₂ ▸ width)
  obtain ⟨md,om,_,st⟩ := lawfulWidth.iff.mp law
  have d₀ := strong_issuers v₀ l sub md om (ordinal_succ_native o) (at_top _ _) st
  obtain ⟨R₁,Y₁,j₁,code⟩ := d₀.2.2 _ wd mw
  obtain ⟨r⟩ := choose_local_move (issuerCode.read l v₀ md om mw wd (ordinal_succ_native o)
    (at_top _ _) (column_level v₀ sd) ⟨_,v₀.ordinals o (below_top sd) _ ms⟩ code)
    (v₀.trans o (below_top sd))
  exact r.testedAt b v₂ e₂ small a v₁ e₁ w₀ g m
    (r.savedBelow a sd ms sub ((ord_mem o md).1 _ om _ tw) mark m save.1 low cs
      cw g (save.lowerInside l g wd cw t) t)

end IU13B2.Dyadic.InternalTree.Loom
