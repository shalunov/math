import B2ShiftClipping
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

def shiftedOpening (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X τ W A j i K L Q θ : V.obj) (e : a.ext.obj) :=
  ∃ m κ N Z β μ N' U D U' D', recordHit a d
    (V.ordered V.empty (V.ordered V.empty V.empty)) κ N e ∧
    a.ext.app a.F e = a.emb.j m ∧ rootOffer G a d c X τ W A j K (a.emb.j m) ∧
    V.mem (plusThree V β) j ∧ V.mem κ μ ∧
    V.atPair L (V.ordered V.empty (V.ordered μ N')) β ∧
    replyReads G a.H δ (V.ordered X V.empty) μ β U D N' ∧
    (∃ H A₁ γ T, playRow V G.C A₁ (V.app H γ) j (plusThree V j) U' D' T ∧
      ∃ U₁ D₁, playRow V G.C A₁ (V.app H γ) i (plusThree V i) U₁ D₁ T ∧
        namedReads G a.H δ (V.ordered X V.empty) μ j i U' D' U₁ D₁ N') ∧
    (∃ Z', lawfulWidth V V.omega δ Z' μ ∧
      chosenStretch G a d (V.ordered X V.empty) U D Z' μ) ∧
    acceptedShift a Q m κ μ N' Z θ

theorem descentBook.shiftedOpeningAt
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (s₀ : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (w : wordAt a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy) a₀.ext.empty ww)
    (e₀ : a₀.ext.mem oo a₀.ext.omega) (o : V.Ordinal θ) (dt : V.mem δ θ) :
    ∃ e, a₀.ext.mem oo e ∧ shiftedOpening G a₀ d c X τ W A₀ j i K L Q θ e := by
  have r := ((sectionLevels.read _ _ _ _).2 _ w.1 _).mp w.2.1
  obtain ⟨n,u,v,f,t⟩ := entryBack.make w.1 w.2.2 r
  have hn := a₀.emb.inj _ _ (t.2.2.2.2.1.trans a₀.emb.zero.symm)
  have hf := a₀.emb.inj _ _ (t.2.2.2.2.2.1.trans ((rootWord.empty w).trans a₀.emb.zero.symm))
  subst n f
  have hu := noPrefixOfZero t.2.2.1
  have hv := noPrefixOfZero t.2.2.2.1
  subst u v
  have base := p₀.onWord t.1 t.2.1
  have ar := p₀.1.narrow base.parameter
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,T,U,D,U',D',left,right,_⟩ := ar.large.matching
  obtain ⟨β,R,U₁,D₁,_,y,_,bj,_,row,eq⟩ := ar.shrink left
  obtain ⟨P,g⟩ := h.bank V.empty β
  obtain ⟨e,κ,N,Z,late,hit,z,ps⟩ := t.prepared l s₀ d₀ base p₀.clock.1 p₀.clock.2
    V.laws.infinity.1.1 e₀ g.1
  have up := h.admit (at_top _ _) p₀.clock.2 (fun _ => rfl) t.1 t.2.1 hit z
  have oj := p₀.clock.1
  have b₂ := oj.1 _ bj _ (at_top _ _)
  have b₀ := oj.1 _ (oj.1 _ b₂ _ (at_top _ _)) _ (at_top _ _)
  obtain ⟨H',diag,rd⟩ := base.expose l.1 a₀.levelsOk row
  obtain ⟨Z',z'⟩ := jointMark.make l.1 a₀.levelsOk diag.bound a₀.rankMap
  obtain ⟨μ,k,md,card,ow,st⟩ := woodin_strong_above l a₀.levelsOk z'.small z.upperWidth.1
  have law := lawfulWidth.iff.mpr ⟨md,ow,card,st⟩
  obtain ⟨N',nk,clip⟩ := diag.clip md (V.app W τ) R
  have sm := rank_limit_closed_ordered a₀.levelsOk l.1.1.1 (inaccessible_no_last_rank l.1)
    (a₀.levelsOk.ordinals l.1.1.1 (at_top _ _) _ md) nk
  have r₀ : V.atPair L (V.ordered V.empty (V.ordered μ N')) β :=
    (h.reply _ _ _).mpr ⟨h.words _ _ t.1 t.2.1,sm,below_top b₀,y,_,_,μ,N',_,_,_,rfl,rfl,
      rfl,rfl,rfl,row.fragment a₀.levelsOk md clip⟩
  have section₀ := h.openingSection (κ := κ) (p := V.empty) (N := N) rfl up b₂ g
  have shift := h.accept ps k law.1 (p := V.empty) (n := V.empty) (v := V.empty) rfl up g r₀ o dt section₀
  refine ⟨e,late,_,κ,N,Z,β,μ,N',U₁,D₁,U,D,hit,hit.2.1,⟨κ,N,V.empty,rfl,up,z⟩,bj,k,r₀,rd _ _ md clip,
    ⟨H,A,γ,T,left,U',D',right,?_⟩,⟨Z',law,law.stretch d₀ diag z'⟩,shift⟩
  apply ar.large.realize l.1 a₀.levelsOk law.1 left right
  exact ar.expand l.1 a₀.levelsOk eq law.1 clip

end IU13B2.Dyadic.InternalTree.Loom
