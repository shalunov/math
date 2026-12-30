import B2SubtreePacket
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
theorem firstBook.subtreeChild (nd : V.mem ν δ) :
    ∃ e m' κ', V.mem ν κ' ∧ V.mem μ κ' ∧ V.mem κ' δ ∧
      subtreePacket G a₀ d c X ξ τ W A₀ j i K L Q θ m κ μ Y Z xx yy II JJ e m' κ' := by
  obtain ⟨e,m',κ',v₀,lo,kd,mc⟩ := h.mountChild l symbol d₀ o dt pr st nd
  refine ⟨e,m',κ',v₀,lo,kd,mc,?_⟩
  obtain ⟨ch,u,v,f,N',β',μ',Y',Z',w,at₁,sl,cl,η,F,ℓ,R,M,g,F',ℓ',R',M',g',
    r,s,a,ed,_,ke,_,lk,rp,sp⟩ := mc
  have lv := a₀.levelsOk
  have oδ := l.1.1.1
  have low := rank_pair_mem l.1 lv r.issuer.ax s.issuer.ax
  obtain ⟨σ,lg,sd,ws,y,_⟩ := h.rankAfter l symbol d₀ o dt pr st low s.issuer.ellδ
  have ts := lv.trans oδ (below_top sd)
  have z₁ := ts _ y _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have z₂ := ts _ y _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have sm := column_level lv sd
  obtain ⟨t,tr⟩ := r.enlarge z₁ sm ts
  obtain ⟨z,zs⟩ := s.enlarge z₂ sm ts
  obtain ⟨ρ,lp,pd,ls,p,b⟩ := h.wider l symbol d₀ o dt pr st t z lg sd ws
  have lt : V.mem η σ := by
    rcases oδ.2.2 _ _ ed sd with eq|lt'|lt'
    · subst η
      exact (IU16410.not_self V _ z₁).elim
    · exact lt'
    have q : V.mem (V.app a₀.H σ) (V.app a₀.H η) :=
      (lv.2 _ (below_top ed) _).mpr ⟨σ,lt',fun _ v => v⟩
    exact (IU16410.not_self V _ (ts _ z₁ _ q)).elim
  have ks := lg.1.1.1 _ ws _ z.issuer.kell
  have adj := lv.ordinals oδ (below_top sd)
  refine ⟨u,v,f,N',β',μ',Y',Z',w,at₁,sl,cl,η,F,ℓ,R,M,g,F',ℓ',R',M',g',σ,ρ,r,s,t,z,p,
    lg,lp,lk,ws,ls,pd,lt,rp,sp,tr,zs,rp.expand tr,sp.expand zs,b,?_,
    t.step.ordinal_sub_image t.before t.after (adj _ ks) (ord_mem oδ kd) _ lk,
    st.childGap rp a ed ch.large ke lk⟩
  exact b.carrier.jump _ ((t.step.mem_iff (adj _ (lg.1.1.1 _ ws _ sp.late)) (adj _ ws)).mpr sp.late)

end IU13B2.Dyadic.InternalTree.Loom
