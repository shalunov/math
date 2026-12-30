import B2IssuerMissed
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

variable {C EL ER ML MR Fl Fr Bdy : V.obj}

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)

variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)

/- Two distinct cofinal options at the very same opening are placed
   below a single first carrier. The first issuer cut cannot equal both.
   Hence one option fails the square even allowing a different choice of
   issuer at that width. The opening, old legality and Q remain fixed. -/
include h l symbol d₀ o dt in
theorem firstBook.missed
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)
    (nd : V.mem ν δ) :
    ∃ e m' κ', V.mem ν κ' ∧ V.mem μ κ' ∧ V.mem κ' δ ∧
      missedChild G a₀ d c X ξ τ W A₀ j i K L Q θ m κ μ Y Z xx yy II JJ e m' κ' := by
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
  obtain ⟨e₂,m₂,κ₂,hi₂,lo₂,lt₂,ch₂⟩ := h.children l symbol d₀ o dt pr st lt
  obtain ⟨η,large,ed,ke₂,fx,closed⟩ := h.rankAfter l symbol d₀ o dt pr st fs lt₂
  have ke := large.1.1.1 _ ke₂ _ hi₂
  have kk := large.1.1.1 _ (large.1.1.1 _ ke _ lk) _ kl
  have adj := a₀.levelsOk.ordinals l.1.1.1 (below_top ed)
  obtain ⟨r,rp⟩ := first _ (column_level a₀.levelsOk ed)
    (a₀.levelsOk.trans l.1.1.1 (below_top ed)) (adj _ kk)

  have cl := closed _ kk
  obtain ⟨p,D,χ,test⟩ := r.issue.singlePoint r.before r.after r.step.1 cl
  by_cases eq : κ' = χ
  · have ne : κ₂ ≠ χ := by
      intro w
      rw [eq,w] at hi₂
      exact not_self hi₂
    have sub := (ord_mem l.1.1.1 lt₂).1 _ hi₂
    exact ⟨e₂,m₂,κ₂,sub _ xn,lo₂,lt₂,
      firstBook.miss_on ch₂ r rp large ed fx ke₂ cl (sub _ lk) test ne⟩
  exact ⟨e,m',κ',xn,lo,lt,firstBook.miss_on ch r rp large ed fx ke cl lk test eq⟩

theorem missedChild.mount
    (ch : missedChild G a₀ d c X ξ τ W A₀ j i K L Q θ m κ μ Y Z xx yy II JJ ee n ν) :
    mountedChild G a₀ d c X ξ τ W A₀ j i K L Q θ m κ μ Y Z xx yy II JJ ee n ν := by
  obtain ⟨h,u,v,f,N',β',μ',Y',Z',w,at₁,sl,clear,η,F,ℓ,R,M,g,F',ℓ',R',M',g',r,s,
    large,ed,fx,ke,cl,lk,rp,sp,_⟩ := ch
  exact ⟨h,u,v,f,N',β',μ',Y',Z',w,at₁,sl,clear,η,F,ℓ,R,M,g,F',ℓ',R',M',g',r,s,
    large,ed,fx,ke,cl,lk,rp,sp⟩


end IU13B2.Dyadic.InternalTree.Loom
