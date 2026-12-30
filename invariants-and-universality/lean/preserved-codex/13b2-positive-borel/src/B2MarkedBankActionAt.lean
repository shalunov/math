import B2MarkedBankLater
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


theorem markedLetter.chooseAction
    (z : markedLetter G a₀ d c X τ W A₀ j K f n u v m κ p N U Z)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (bank : bookAhead G a₀ d X τ W A₀ j i L f β P R' Z₂ Z₁ U)
    (ν₀ : V.mem ν δ)
    (root : ampleCarrier V δ a₀.H D) (s₀ : stageTower V D)
    (qd : V.mem Q D) (hd : V.mem δ D) :
    ∃ μ Y η ℓ θ R M g, ∃ r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η),
      ∃ T i', V.mem ν μ ∧ V.mem κ μ ∧ highRow G a₀ d X f τ W A₀ j i L β μ Y ∧
      V.atPair U μ Y ∧ V.mem Y (V.app a₀.H η) ∧
      returnFrame a₀ Q m κ μ Y Z θ η ℓ R M g r ∧ Inaccessible V ℓ ∧
      rootedAction r D T i' ∧ cutStep V D D T i' ℓ (fun _ => True) ∧
      ¬V.atPair Q m (V.ordered μ Y) ∧ V.atPair (V.app i' Q) (V.app i' m) (V.ordered μ Y) ∧
      V.app i' δ = δ := by
  have o := ordinal_succ_native l.1.1.1
  have dt := at_top V δ
  obtain ⟨χ,_,cd,vχ,iχ,_⟩ := a₀.highRank l
    (a₀.levelsOk.ordinals l.1.1.1 (at_top _ _) _ z.record.upperWidth.1) ν₀
  have aχ := ordinal_in_actual_rank l.1.1.1 a₀.levelsOk (below_top cd)
    (ord_mem l.1.1.1 z.record.upperWidth.1) iχ
  obtain ⟨μ,Y,bχ,row,hit⟩ := bank.grow _ cd
  have w := (ord_mem l.1.1.1 row.large).1 _ bχ _ vχ
  have k := (ord_mem l.1.1.1 row.large).1 _ bχ _ aχ
  have oj := h.arena.large.matching.1
  have no := h.clears (β:=β) l.1 z.tag z.upper z.record
  obtain ⟨⟨F,mark⟩,absent⟩ := h.book.testMark oj z.mark z.tag z.upper bank.bank row bank.filter hit k l.1 no
  have v := a₀.levelsOk
  have code := ((h.book.reply _ _ _).mp row.late).2.1
  obtain ⟨η,a,ed,t,p₀,_⟩ := a₀.highRank l
    (rank_pair_mem l.1 v (rank_pair_mem l.1 v mark.small mark.tag) code) row.large
  have tr := v.trans l.1.1.1 (below_top ed)
  have s := tr _ (tr _ p₀ _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)))
  have fy := s _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have my := s _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have y := tr _ p₀ _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨ℓ,R,M,g,r,q,li,c,s⟩ := mark.fullCover l o dt ed fy (a.1.1.1 _ t _ k)
  obtain ⟨rp,read⟩ := h.book.activeMount mark r absent y q t k
  have fm : returnFrame a₀ Q m κ μ Y Z (V.succ δ) η ℓ R M g r := ⟨a,ed,t,q,rp,read,s⟩
  have lg := (mark.exact fy r li c a ed (a.1.1.1 _ t _ k)).1
  obtain ⟨T,i',act,step,neg,pos⟩ := fm.action l lg root s₀ (h.book.section l.1 m).1 qd my
  exact ⟨_,_,_,_,_,_,_,_,r,T,i',w,k,row,hit,(sharp_ambient_ordered_mem_fields tr y).2,
    fm,lg,act,step,neg,pos,act.fixesWoodin fm l root s₀ lg hd⟩

end IU13B2.Dyadic.InternalTree.Loom
