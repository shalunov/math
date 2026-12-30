import B2FirstHeight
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

/-- Given the actual parent values at the opening, its legal low answer
    allows arbitrarily late first children with empty shifted sections. -/
theorem descentBook.lowChild (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (s₀ : entrySymbol G c) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (w : wordAt a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy)
      (a₀.ext.succ a₀.ext.empty) ww)
    (par : a₀.ext.mem (a₀.ext.app II a₀.ext.empty) a₀.ext.omega)
    (tag : moveTag V m κ p V.empty V.empty N)
    (hit : a₀.ext.app a₀.F (a₀.ext.app II a₀.ext.empty) = a₀.emb.j m)
    (val : a₀.emb.j (V.ordered V.omega Y) = a₀.ext.app JJ a₀.ext.empty)
    (rd : V.atPair L (V.ordered V.empty (V.ordered V.omega Y)) (V.succ τ)) :
    ∃ e m', a₀.ext.mem e a₀.ext.omega ∧ a₀.ext.mem (a₀.ext.app II a₀.ext.empty) e ∧
      a₀.ext.app a₀.F e = a₀.emb.j m' ∧
      a₀.ext.mem (a₀.ext.app (a₀.emb.j d) (a₀.emb.j m))
        (a₀.ext.app (a₀.emb.j d) (a₀.emb.j m')) ∧
      retainedOffer G a₀ d c X ξ τ W A₀ K L xx II JJ a₀.ext.empty (a₀.emb.j m') ∧
      noShift V δ a₀.H Q m' := by
  have r := ((sectionLevels.read _ _ _ _).2 _ w.1 _).mp w.2.1
  obtain ⟨n,u,v,f,t⟩ := entryBack.make w.1 w.2.2 r
  have eq : n = V.succ V.empty := a₀.emb.inj _ _ (by rw [a₀.emb.succ,a₀.emb.zero,t.2.2.2.2.1])
  subst n
  have z := V.laws.infinity.1.1
  have base := p₀.onWord t.1 t.2.1
  have j₁ := ((h.reply _ _ _).mp rd).2.2.1
  have o := ord_mem (ordinal_succ_native p₀.clock.1) j₁
  obtain ⟨e,k,Y',Z,y,s,rec₀,_⟩ := t.prepared l s₀ d₀ base o (at_top _ _) z par
    (P := V.empty) (fun _ a => (V.laws.empty_spec _ a).elim)
  have up := h.admit j₁ (at_top _ _) (fun q => (V.laws.empty_spec _ (q ▸ at_top V V.empty)).elim)
    t.1 t.2.1 s rec₀
  have growth := s.2.2.2 _ y
  rw [hit,← s.2.2.1,s.2.1] at growth
  refine ⟨e,_,s.1,y,s.2.1,growth,?_,h.lowest_shift p₀.clock.1 up⟩
  have zm : a₀.ext.mem (a₀.emb.j V.empty) (a₀.ext.succ a₀.ext.empty) := by
    rw [a₀.emb.zero]; exact at_top _ _
  refine ⟨V.empty,V.empty,u,v,V.empty,f,_,k,V.omega,Y',Y,V.succ τ,z,zm,z,zm,blankWord _ _,
    t.2.1,fun _ a => (V.laws.empty_spec _ a).elim,?_,?_,?_,rfl,rec₀.upperWidth.2,rd,rfl,up,rec₀⟩
  · rw [t.2.2.2.2.1]
    exact t.2.2.2.2.2.2.1
  · rw [a₀.emb.zero,hit]
    have b₁ := (moveTag.lift a₀.emb).mpr tag
    rw [a₀.emb.zero] at b₁
    exact ⟨_,_,_,_,b₁,fun x => iff_of_false (a₀.ext.laws.empty_spec _)
      (fun r => a₀.ext.laws.empty_spec _ r.1)⟩
  rw [a₀.emb.zero]
  exact val

end IU13B2.Dyadic.InternalTree.Loom
