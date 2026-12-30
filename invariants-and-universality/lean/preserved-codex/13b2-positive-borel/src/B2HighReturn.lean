import B2LowChild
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

structure highRow (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d X f τ W A₀ j i L β μ N : V.obj) : Prop where
  tall : V.mem (plusThree V β) j
  large : V.mem μ δ
  early : V.atPair L (V.ordered f (V.ordered μ N)) β
  late : V.atPair L (V.ordered f (V.ordered μ N)) j
  same : ∃ R T U D U' D' U₁ D₁ Z,
    playRow V G.C A₀ (V.app W τ) β (plusThree V β) U D R ∧
    playRow V G.C A₀ (V.app W τ) j (plusThree V j) U' D' T ∧
    replyReads G a.H δ (V.ordered X f) μ β U D N ∧
    namedReads G a.H δ (V.ordered X f) μ j i U' D' U₁ D₁ N ∧
    lawfulWidth V V.omega δ Z μ ∧ chosenStretch G a d (V.ordered X f) U' D' Z μ

/-- Choose the bank before the new critical point. At every later
    width bound we get a single reply which also has a high realization
    at j. It can be used as the parent row at that same height. -/
theorem descentBook.highRows
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (nw : V.mem n V.omega) (m : V.Map f n ξ) :
    ∃ β P, shiftBank a₀ f β L P ∧ V.mem (plusThree V β) j ∧
      ∀ κ, V.mem κ δ → ∃ μ N, V.mem κ μ ∧ highRow G a₀ d X f τ W A₀ j i L β μ N := by
  have base := p₀.onWord nw m
  have ar := p₀.1.narrow base.parameter
  obtain ⟨oj,_,_,_,_,_,_,_,_,_,_,T,U,D,U',D',left,right,_⟩ := ar.large.matching
  obtain ⟨β,R,U₁,D₁,_,y,_,bj,_,row,eq⟩ := ar.shrink left
  obtain ⟨P,g⟩ := h.bank f β
  refine ⟨β,P,g,bj,?_⟩
  intro κ kd
  have high : playRow V G.C A₀ (V.app W τ) j (plusThree V j) U D T :=
    ⟨left.height,left.localRank,fun _ w => left.contains _ (ar.contain.1 _ w),left.point,left.truth,
      fun _ _ cc az => left.reads _ _ cc (ar.contain.2 _ az)⟩
  obtain ⟨H',diag,_⟩ := base.expose l.1 a₀.levelsOk high
  obtain ⟨Z',z'⟩ := jointMark.make l.1 a₀.levelsOk diag.bound a₀.rankMap
  obtain ⟨μ,k,md,card,ow,st⟩ := woodin_strong_above l a₀.levelsOk z'.small kd
  have law := lawfulWidth.iff.mpr ⟨md,ow,card,st⟩
  obtain ⟨N,nk,clip⟩ := diag.clip md (V.app W τ) R
  have sm := rank_limit_closed_ordered a₀.levelsOk l.1.1.1 (inaccessible_no_last_rank l.1)
    (a₀.levelsOk.ordinals l.1.1.1 (at_top _ _) _ md) nk
  have b₂ := oj.1 _ bj _ (at_top _ _)
  have b₀ := oj.1 _ (oj.1 _ b₂ _ (at_top _ _)) _ (at_top _ _)
  have full := ar.expand l.1 a₀.levelsOk eq md clip
  obtain ⟨_,_,read⟩ := base.expose l.1 a₀.levelsOk row
  have narrow : namedClipping G a₀.H δ (V.ordered X f) (V.app W τ) T μ N := by
    intro c z
    rw [clip]
    refine and_congr_right fun cc => and_congr_right fun _ => ?_
    unfold typeTrial
    apply exists_congr
    intro g
    apply exists_congr
    intro a
    apply exists_congr
    intro y
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun my => ?_
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      eq _ _ cc ((ar.inputs _).mpr my)
  exact ⟨μ,N,k,bj,md,
    (h.reply _ _ _).mpr ⟨h.words _ _ nw m,sm,below_top b₀,y,_,_,μ,N,_,_,_,rfl,rfl,rfl,rfl,rfl,
      row.fragment a₀.levelsOk md clip⟩,
    (h.reply _ _ _).mpr ⟨h.words _ _ nw m,sm,at_top _ _,p₀.clock.2,_,_,μ,N,_,_,_,rfl,rfl,rfl,rfl,rfl,
      high.fragment a₀.levelsOk md narrow⟩,
    R,T,U₁,D₁,U,D,U',D',Z',row,high,read _ _ md clip,
    ar.large.realize l.1 a₀.levelsOk md left right full,law,law.stretch d₀ diag z'⟩

end IU13B2.Dyadic.InternalTree.Loom
