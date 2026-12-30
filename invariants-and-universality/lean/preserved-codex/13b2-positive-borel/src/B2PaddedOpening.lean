import B2PaddedPolicy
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


theorem firstBook.paddedOpening
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (e₀ : a₀.ext.mem oo a₀.ext.omega) (bd : V.mem ρ δ) :
    ∃ m κ N β μ Y Z II JJ η ℓ R M g,
    ∃ r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η),
      a₀.ext.mem oo (a₀.ext.app II a₀.ext.empty) ∧
      savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ ∧
      V.mem ρ η ∧ returnFrame a₀ Q m κ μ Y Z θ η ℓ R M g r ∧
      ∀ ν, V.mem ν δ → ∃ e m' κ' χ σ,
        ∃ t : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H σ),
        initialChild G a₀ d c X ξ τ W A₀ j i K L Q θ xx yy II JJ e m' κ' ∧
        V.mem ν κ' ∧ V.mem ℓ κ' ∧ V.mem κ' χ ∧ Inaccessible V χ ∧
        V.mem χ σ ∧ Inaccessible V σ ∧ V.mem σ δ ∧ fixedSlice t r ∧
        cutStep V (V.app a₀.H σ) (V.app a₀.H σ) t.T t.f ℓ (fun _ => True) ∧
        (∃ Q', V.mem Q' (V.app a₀.H σ) ∧ boxRestriction V Q (V.app a₀.H χ) Q' ∧
          V.sub Q' Q ∧ ¬V.atPair Q' m (V.ordered μ Y) ∧
          V.atPair (V.app t.f Q') (V.app t.f m) (V.ordered μ Y)) ∧
        (∃ T f, V.mem T (V.app a₀.H δ) ∧ V.mem f (V.app a₀.H δ) ∧
          cutStep V (V.app a₀.H σ) t.T T f κ' (fun x => V.mem x ℓ)) := by
  obtain ⟨m,κ,N,β,μ,Y,Z,II,JJ,η,ℓ,R,M,g,r,late,st,b,p,ex,_,next⟩ :=
    h.nestedChartAt l symbol d₀ o dt pr e₀ bd
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,late,st,b,p,?_⟩
  have old : V.mem m (V.app a₀.H δ) := by
    obtain ⟨_,_,_,_,⟨_,_,_,e,u,_⟩,_⟩ := st
    rw [a₀.emb.inj _ _ e]
    exact ((h.book.upper _ _ _).mp u).2.1
  obtain ⟨α,ad,mα⟩ := (a₀.levelsOk.2 δ (at_top _ _) m).mp old
  intro ν nd
  have o₁ := l.1.1.1
  obtain ⟨ζ,z₁,z₂⟩ : ∃ ζ, V.mem ζ δ ∧ ∀ x, V.mem x δ → V.mem ζ x →
      V.mem ν x ∧ V.mem α x := by
    rcases o₁.2.2 _ _ nd ad with e|e|e
    · exact ⟨ν,nd,fun _ _ t => ⟨t,e ▸ t⟩⟩
    · exact ⟨α,ad,fun _ w t => ⟨(ord_mem o₁ w).1 _ t _ e,t⟩⟩
    exact ⟨ν,nd,fun _ w t => ⟨t,(ord_mem o₁ w).1 _ t _ e⟩⟩
  obtain ⟨e,m',κ',χ,σ,t,ch,nk,lk,kc,cs,cs',big,sd,fixed,hit,y,_,_,_,_,_,_,f⟩ := next _ z₁
  have v := a₀.levelsOk
  have cd := o₁.1 _ sd _ cs'
  have w := z₂ _ (o₁.1 _ cd _ kc) nk
  have ls := big.1.1.1 _ cs' _ (cs.1.1.1 _ kc _ lk)
  have es := big.1.1.1 _ ls _ p.beyond
  have ke := p.large.1.1.1 _ p.before _ st.2.2.2.2.2.2.1
  obtain ⟨H₁,u⟩ := v.restrict o₁ sd
  obtain ⟨H₂,v₂⟩ := v.restrict o₁ p.small
  have e₁ := v.agree u o₁ (below_top sd) (at_top _ _)
  have e₂ := v.agree v₂ o₁ (below_top p.small) (at_top _ _)
  exact ⟨_,_,_,_,_,t,ch,w.1,lk,kc,cs,cs',big,sd,fixed,
    fixed.paddedStep big u e₁ p.large v₂ e₂ ke es ls y.1,
    hit.shortLegality big sd cs' (cs.1.1.1 _ kc _ (ch.large.1.1.1 _ lk _ t.issuer.kell))
      y.1 (h.book.section l.1 m).1 ((v.2 _ (below_top cd) _).mpr ⟨_,cs.1.1.1 _ kc _ w.2,mα⟩),
    f.returned big u e₁ v o₁ sd p.large es p.beyond p.before ch.large⟩

end IU13B2.Dyadic.InternalTree.Loom
