import B2FixedTreeMissing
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

theorem savedOpening.childGap
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)
    {r : localMove V δ a₀.H Z κ ℓ θ R B f (V.app a₀.H η)}
    (rp : shiftMount a₀ Q m κ μ Y Z θ (V.app a₀.H η) ℓ R B f F r)
    (a : Inaccessible V η) (ed : V.mem η δ)
    (b : Inaccessible V κ') (ke : V.mem κ' η) (lk : V.mem ℓ κ') :
    ¬seedClosed V κ' r.T := by
  have h := r.issuer
  have lev := a₀.levelsOk
  have w := h.h.1.1
  have kd := w.1 _ ed _ ke
  have md := w.1 _ h.ellδ _ rp.late
  have me := a.1.1.1 _ (a.1.1.1 _ ke _ lk) _ rp.late
  obtain ⟨V₁,y⟩ := lev.restrict w ed
  obtain ⟨V₂,z⟩ := lev.restrict w md
  obtain ⟨V₃,g⟩ := lev.restrict w kd
  have base : chartBase V (V.app a₀.H η) := by
    rw [lev.agree y w (below_top ed) (at_top _ _)]
    exact chartBase.rank a y
  obtain ⟨_,_,_,_,_,_,km,row,_⟩ := st
  apply r.noWideSeeds base z (row.inaccessible h.h) km rp.late _ b g lk
  rw [← lev.agree z w (below_top md) (at_top _ _)]
  exact lev.mono w (below_top ed) me

/-- The high successor is a real selected child. Even though both
    local arrows exist, the second one cannot use the ambient closure
    hypothesis on the first target. -/
theorem firstBook.exactGap
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)
    (nd : V.mem ν δ) :
    ∃ e m' κ', V.mem ν κ' ∧ initialChild G a₀ d c X ξ τ W A₀ j i K L Q θ xx yy II JJ e m' κ' ∧
    ∃ η F ℓ R M g μ' Y' Z' F' ℓ' R' M' g',
    ∃ r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η),
    ∃ s : localMove V δ a₀.H Z' κ' ℓ' θ R' M' g' r.T,
      shiftMount a₀ Q m κ μ Y Z θ (V.app a₀.H η) ℓ R M g F r ∧
      shiftMount a₀ Q m' κ' μ' Y' Z' θ r.T ℓ' R' M' g' F' s ∧
      seedClosed V κ (V.app a₀.H η) ∧ ¬seedClosed V κ' r.T := by
  obtain ⟨e,m',κ',v,_,_,ch,_,_,_,_,_,μ',Y',Z',_,_,_,_,η,F,ℓ,R,M,g,F',ℓ',R',M',g',
    r,s,a,ed,_,ke,cl,lk,rp,sp⟩ := h.mountChild l symbol d₀ o dt pr st nd
  exact ⟨e,m',κ',v,ch,η,F,ℓ,R,M,g,μ',Y',Z',F',ℓ',R',M',g',r,s,rp,sp,cl,
    st.childGap rp a ed ch.large ke lk⟩

end IU13B2.Dyadic.InternalTree.Loom
