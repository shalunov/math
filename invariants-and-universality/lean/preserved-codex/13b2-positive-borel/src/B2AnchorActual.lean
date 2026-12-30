import B2AnchorReturn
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

include h l symbol d₀ o dt pr in
theorem firstBook.anchoredReturnAt (e₀ : a₀.ext.mem oo a₀.ext.omega) (bd : V.mem ρ δ) :
    ∃ m κ N β μ Y Z II JJ η ℓ R M g,
    ∃ r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η),
      a₀.ext.mem oo (a₀.ext.app II a₀.ext.empty) ∧
      savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ ∧
      V.mem ρ η ∧ returnFrame a₀ Q m κ μ Y Z θ η ℓ R M g r ∧
      exactStrength V δ a₀.H ℓ r.T ∧ belowCriticalClosed V κ r.T ∧
      ∀ ν, V.mem ν δ → ∃ e m' κ' χ σ,
        ∃ t : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H σ),
        initialChild G a₀ d c X ξ τ W A₀ j i K L Q θ xx yy II JJ e m' κ' ∧
        V.mem ν κ' ∧ V.mem ℓ κ' ∧ V.mem κ' χ ∧ Inaccessible V χ ∧
        V.mem χ σ ∧ Inaccessible V σ ∧ V.mem σ δ ∧ fixedSlice t r ∧
        shiftMount a₀ Q m κ μ Y Z θ (V.app a₀.H σ) ℓ R M g (V.app a₀.H η) t ∧
        exactStrength V δ a₀.H ℓ t.T ∧ belowCriticalClosed V κ t.T ∧
        ¬seedClosed V κ' t.T ∧
        anchoredReturn V t.T (V.app a₀.H η) (V.app a₀.H σ) (V.app a₀.H δ) μ χ ∧
        ∀ w, V.mem μ w → V.mem w χ → anchoredReturn V t.T (V.app a₀.H η) (V.app a₀.H σ) (V.app a₀.H δ) μ w := by
  obtain ⟨m,κ,N,β,μ,Y,Z,II,JJ,η,ℓ,R,M,g,r,late,st,b,p,ex,cl,next⟩ :=
    h.strongReturn l symbol d₀ o dt pr e₀ bd
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,late,st,b,p,ex,cl,?_⟩
  intro ν nd
  obtain ⟨e,m',κ',χ,σ,t,ch,nk,lk,kc,cs,cs',big,sd,fixed,hit,y,cl',fail,_,_⟩ := next _ nd
  obtain ⟨H₁,v⟩ := a₀.levelsOk.restrict l.1.1.1 p.small
  obtain ⟨H₂,v'⟩ := a₀.levelsOk.restrict l.1.1.1 sd
  have eq := a₀.levelsOk.agree v l.1.1.1 (below_top p.small) (at_top _ _)
  have eq' := a₀.levelsOk.agree v' l.1.1.1 (below_top sd) (at_top _ _)
  have cs₂ := inaccessible_no_last_rank big _ cs'
  have ks := below_top (cs.1.1.1 _ kc _ (ch.large.1.1.1 _ lk _ r.issuer.kell))
  have offers := h.seedWidths l symbol d₀ o dt pr st t hit big sd ks cs₂ p.reads
  have sx := a₀.levelsOk.ordinals l.1.1.1 (below_top sd) _ cs₂
  have inc := t.step.ordinal_sub_image t.before t.after sx (ord_mem big.1.1 cs₂)
  have close : ∀ w, V.mem μ w → V.mem w (V.succ χ) →
      anchoredReturn V t.T (V.app a₀.H η) (V.app a₀.H σ) (V.app a₀.H δ) μ w :=
    fun _ mw wc => (offers _ (inc _ wc) mw).anchor p.large v eq big v' eq'
      (p.originalIn fixed) (t.before _ fixed.inside) p.before (big.1.1.1 _ cs₂ _ wc)
      l.1 a₀.levelsOk (column_level a₀.levelsOk sd)
  have mc := cs.1.1.1 _ kc _ (ch.large.1.1.1 _ lk _
    ((ord_mem l.1.1.1 r.issuer.ellδ).1 _ p.beyond _ p.before))
  exact ⟨_,_,_,_,_,t,ch,nk,lk,kc,cs,cs',big,sd,fixed,hit,y,cl',fail,
    close _ mc (at_top _ _),fun _ m' w' => close _ m' (below_top w')⟩

end IU13B2.Dyadic.InternalTree.Loom
