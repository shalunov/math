import B2ReturnChronology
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


variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)

include h l symbol d₀ o dt pr st in
theorem firstBook.laterChild {M g : V.obj}
    {r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η)}
    (p : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M g r)
    (nd : V.mem ν δ) :
    ∃ e m' κ' χ σ, ∃ t : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H σ),
      initialChild G a₀ d c X ξ τ W A₀ j i K L Q θ xx yy II JJ e m' κ' ∧
      V.mem ν κ' ∧ V.mem ℓ κ' ∧ V.mem κ' χ ∧ Inaccessible V χ ∧
      V.mem χ σ ∧ Inaccessible V σ ∧ V.mem σ δ ∧ fixedSlice t r ∧
      shiftMount a₀ Q m κ μ Y Z θ (V.app a₀.H σ) ℓ R M g (V.app a₀.H η) t ∧
      ¬seedClosed V κ' t.T ∧
      returnComparison V t.T (V.app a₀.H η) μ χ ∧
      ∀ w, V.mem μ w → V.mem w χ → returnComparison V t.T (V.app a₀.H η) μ w := by
  have ld := r.issuer.ellδ
  obtain ⟨bound,bδ,d₁,d₂⟩ : ∃ a, V.mem a δ ∧ V.mem ℓ a ∧ V.mem ν a := by
    rcases l.1.1.1.2.2 _ _ ld nd with eq|sm|sm
    · exact ⟨_,inaccessible_no_last_rank l.1 _ nd,by rw [eq]; exact at_top _ _,at_top _ _⟩
    · exact ⟨_,inaccessible_no_last_rank l.1 _ nd,below_top sm,at_top _ _⟩
    exact ⟨_,inaccessible_no_last_rank l.1 _ ld,at_top _ _,below_top sm⟩
  obtain ⟨e,m',κ',hi,lo,kd,ch⟩ := h.children l symbol d₀ o dt pr st bδ
  have lk := ch.large.1.1.1 _ hi _ d₁
  have nk := ch.large.1.1.1 _ hi _ d₂
  obtain ⟨χ,b,cd,kc,_⟩ := h.rankAfter l symbol d₀ o dt pr st r.issuer.ax kd
  obtain ⟨σ,a,sd,cs,ax,_⟩ := h.rankAfter l symbol d₀ o dt pr st r.issuer.ax cd
  obtain ⟨t,s⟩ := r.enlarge ax (column_level a₀.levelsOk sd)
    (a₀.levelsOk.trans l.1.1.1 (below_top sd))
  have kn := a.1.1.1 _ cs _ kc
  have z := h.nextWidth l symbol d₀ o dt pr st p s a sd
    (below_top (b.1.1.1 _ kc _ lk)) (inaccessible_no_last_rank a _ cs)
  exact ⟨_,_,_,_,_,t,ch,nk,lk,kc,b,cs,a,sd,s,p.mounted.expand s,
    st.childGap (p.mounted.expand s) a sd ch.large kn lk,
    z _ (b.1.1.1 _ kc _ lo) (at_top _ _),fun _ mw wc => z _ mw (below_top wc)⟩

end IU13B2.Dyadic.InternalTree.Loom
