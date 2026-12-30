import B2InsideMounted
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


theorem firstBook.elementaryChild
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
      seedClosed V κ (V.app a₀.H η) ∧ ¬seedClosed V κ' r.T ∧
      V.mem ℓ' r.T ∧ ∃ D T f p, fixedQuotient s D T f p ∧ Elementary V r.T T f ∧
        V.mem μ' (V.app f κ') ∧ V.sub s.I r.T ∧ V.sub s.I T ∧
        NominalSpan V r.T T f s.I ∧ NominalSpan V r.T T f r.T ∧
        ∃ P q z, innerChild s D P q T z f ∧ ∀ x, V.mem x D → V.app p x = V.app z (V.app s.q x) := by
  have op := st.2.2.2.2.2.2.2.2
  obtain ⟨F,ℓ,R,M,g,fs,kl,ld,first⟩ := op.mount
  obtain ⟨bound,bδ,p,q⟩ : ∃ a, V.mem a δ ∧ V.mem ℓ a ∧ V.mem ν a := by
    rcases l.1.1.1.2.2 _ _ ld nd with eq|sm|sm
    · exact ⟨_,inaccessible_no_last_rank l.1 _ nd,by rw [eq]; exact at_top _ _,at_top _ _⟩
    · exact ⟨_,inaccessible_no_last_rank l.1 _ nd,below_top sm,at_top _ _⟩
    exact ⟨_,inaccessible_no_last_rank l.1 _ ld,at_top _ _,below_top sm⟩
  obtain ⟨e,m',κ',hi,lo,lt,ch⟩ := h.children l symbol d₀ o dt pr st bδ
  have lk := (ord_mem l.1.1.1 lt).1 _ hi _ p
  have xn := (ord_mem l.1.1.1 lt).1 _ hi _ q
  have firstChild := ch
  obtain ⟨_,_,_,u,v,f,N',β',μ',Y',Z',w,_,sl,_⟩ := ch
  obtain ⟨F',ℓ',R',M',g',_,kl',ld',second⟩ := sl.2.2.2.2.2.2.2.mount
  obtain ⟨η,a,ed,le,_,closed⟩ := h.rankAfter l symbol d₀ o dt pr st fs ld'
  have ke := a.1.1.1 _ le _ kl'
  have kk := a.1.1.1 _ (a.1.1.1 _ ke _ lk) _ kl
  have adj := a₀.levelsOk.ordinals l.1.1.1 (below_top ed)
  have small := column_level a₀.levelsOk ed
  obtain ⟨r,rp⟩ := first _ small (a₀.levelsOk.trans l.1.1.1 (below_top ed)) (adj _ kk)
  have lT := (issuerTargetOrdinal r.step r.before r.after (ord_mem l.1.1.1 ld') (adj _ le)).1
  have kT := r.after _ lT _ kl'
  obtain ⟨s,sp⟩ := second _ r.small r.after kT
  obtain ⟨ρ,mρ,rd,_,low,_⟩ := h.rankAfter l symbol d₀ o dt pr st small ed
  obtain ⟨P,px,c'⟩ := r.surround a ed mρ rd low
  obtain ⟨D,B',q,T,z,t,cc⟩ := c'.child px s kT
  obtain ⟨p',r₀,read⟩ := cc.quotient
  obtain ⟨sa,p₀,hit⟩ := cc.atSupport lT sp.late
  exact ⟨e,m',κ',xn,firstChild,η,F,ℓ,R,M,g,μ',Y',Z',F',ℓ',R',M',g',r,s,rp,sp,
    closed _ kk,st.childGap rp a ed firstChild.large ke lk,lT,D,T,t,p',r₀,cc.diag,hit.mpr sp.shadow,
    sa,cc.line.2.1,cc.span,p₀,B',q,z,cc,read⟩

end IU13B2.Dyadic.InternalTree.Loom
