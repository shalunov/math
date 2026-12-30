import B2ReturnActive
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


/-- An actual opening at the indicated earlier rank. The factor on
    that rank and the pointwise-fixed larger segment are both retained. -/
structure returnFrame (a : actualAlphabet V δ)
    (Q m κ μ Y Z θ η ℓ R M i : V.obj)
    (r : localMove V δ a.H Z κ ℓ θ R M i (V.app a.H η)) : Prop where
  large : Inaccessible V η
  small : V.mem η δ
  before : V.mem μ η
  beyond : V.mem η ℓ
  mounted : shiftMount a Q m κ μ Y Z θ (V.app a.H η) ℓ R M i (V.app a.H η) r
  reads : ∀ C, earlierWidths V δ κ C → V.mem μ (V.app i C)
  range : ∃ π, Elementary V r.T (V.app i (V.app a.H η)) π ∧
    (∀ x, V.mem x (V.app a.H (V.succ η)) → V.mem x r.T ∧ V.app π x = x) ∧
    ∀ x, V.mem x (V.app a.H η) → V.app π (V.app r.f x) = V.app i x

theorem returnFrame.parent {M i : V.obj} {r : localMove V δ a₀.H Z κ ℓ θ R M i (V.app a₀.H η)}
    (p : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M i r) : V.mem (V.app a₀.H η) r.T := by
  obtain ⟨_,_,t,_⟩ := p.range
  exact (t _ ((a₀.levelsOk.2 _ (below_top (inaccessible_no_last_rank r.issuer.h _ p.small))
    _).mpr ⟨η,at_top _ _,fun _ z => z⟩)).1

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)

include h l symbol d₀ o dt pr st in
theorem firstBook.returnFrameAfter (mark : returnMark a₀ Q m κ μ Y Z F)
    (u : V.mem μ ν) (w : V.mem ν δ) :
    ∃ η ℓ R M g, ∃ r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η),
      V.mem ν η ∧ returnFrame a₀ Q m κ μ Y Z θ η ℓ R M g r := by
  have v := a₀.levelsOk
  have row := st.2.2.2.2.2.2.2.1
  have k := st.2.2.2.2.2.2.1
  have op := st.2.2.2.2.2.2.2.2
  have code := ((h.book.reply _ _ _).mp row.late).2.1
  obtain ⟨η,a,ed,b,j',_⟩ := h.rankAfter l symbol d₀ o dt pr st (rank_pair_mem l.1 v mark.small code) w
  have tr := v.trans l.1.1.1 (below_top ed) _ j'
  have fy := tr _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have y := tr _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have t := a.1.1.1 _ b _ u
  obtain ⟨ℓ,R,M,g,r,q,s⟩ := mark.cover l.1 o dt ed fy (a.1.1.1 _ t _ k)
  obtain ⟨rp,read⟩ := h.book.activeMount mark r op.1 y q t k
  exact ⟨_,_,_,_,_,r,b,a,ed,t,q,rp,read,s⟩

end IU13B2.Dyadic.InternalTree.Loom
