import B2TraceTypeLetters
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


theorem markedLetter.fixedReplies
    (z : markedLetter G a₀ d c X τ W A₀ j K f n u v m κ p N U Z)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (bank : preparedReplies G a₀ d X τ W A₀ j i L f β P U Z₂)
    (x : V.mem ν δ) (o : V.Ordinal θ) (dt : V.mem δ θ) :
    ∃ μ Y Z₁ F η ℓ R M g, ∃ r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η),
      V.mem ν μ ∧ V.mem κ μ ∧ highRow G a₀ d X f τ W A₀ j i L β μ Y ∧
      elasticReply G a₀ X τ W A₀ f j μ Y Z₂ Z₁ ∧
      returnMark a₀ Q m κ μ Y Z F ∧ V.mem F (V.app a₀.H η) ∧
      V.mem m (V.app a₀.H η) ∧ returnFrame a₀ Q m κ μ Y Z θ η ℓ R M g r ∧
      fullAddresses a₀ ℓ ∧ exactStrength V δ a₀.H ℓ r.T := by
  obtain ⟨χ,_,cd,vχ,iχ,_⟩ := a₀.highRank l
    (a₀.levelsOk.ordinals l.1.1.1 (at_top _ _) _ z.record.upperWidth.1) x
  have aχ := ordinal_in_actual_rank l.1.1.1 a₀.levelsOk (below_top cd)
    (ord_mem l.1.1.1 z.record.upperWidth.1) iχ
  obtain ⟨μ,Y,Z₁,bχ,row,hit⟩ := bank.2.2 _ cd
  have w := (ord_mem l.1.1.1 row.large).1 _ bχ _ vχ
  have k := (ord_mem l.1.1.1 row.large).1 _ bχ _ aχ
  have oj := h.arena.large.matching.1
  have no := h.clears (β:=β) l.1 z.tag z.upper z.record
  obtain ⟨F,mark⟩ := h.book.saveMark oj z.mark z.tag z.upper bank.1 row bank.2.1 l.1 no
  have acc := (h.book.earlierAccept oj z.mark z.tag z.upper bank.1 k row
    o dt bank.2.1 l.1 no).1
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
  obtain ⟨rp,read⟩ := h.book.activeMount mark r acc.1 y q t k
  exact ⟨μ,Y,Z₁,F,η,ℓ,R,M,g,r,w,k,row,hit,mark,fy,my,⟨a,ed,t,q,rp,read,s⟩,c,
    mark.exact fy r li c a ed (a.1.1.1 _ t _ k)⟩

end IU13B2.Dyadic.InternalTree.Loom
