import B2TraceTypeShort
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


structure elasticReply (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (X τ W A f j μ N c Z : V.obj) : Prop where
  code : nextSymbol G c
  small : V.mem N (V.app a.H δ)
  law : lawfulWidth V V.omega δ Z μ
  marked : ∃ U D T P i,
    playRow V G.C A (V.app W τ) j (plusThree V j) U D T ∧
    namedClipping G a.H δ (V.ordered X f) (V.app W τ) T μ N ∧
    enduringTests V δ a.H (V.app W τ) T (V.ordered X f) c P ∧
    V.sub Z (V.app a.H δ) ∧ V.mem i V.omega ∧
    ∀ x, V.atPair Z i x ↔ V.mem x P

/-- Refine the B2HighReturn selection at the same two marks. This also
    saves the future extension tests, before any next letter is chosen. -/
theorem firstBook.highReadings
    (p₀ : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (sym : nextSymbol G c) (base : playBase G δ (V.ordered X f) τ W A₀)
    (nw : V.mem n V.omega) (m : V.Map f n ξ) :
    ∃ β P, shiftBank a₀ f β L P ∧ V.mem (plusThree V β) j ∧
      ∀ κ, V.mem κ δ → ∃ μ N Z, V.mem κ μ ∧
        highRow G a₀ d X f τ W A₀ j i L β μ N ∧ elasticReply G a₀ X τ W A₀ f j μ N c Z := by
  have h := p₀.book
  have ar := p₀.arena.narrow base.parameter
  obtain ⟨oj,_,gj,_,_,_,_,_,_,_,_,T,U,D,U',D',left,right,_⟩ := ar.large.matching
  obtain ⟨β,R,U₁,D₁,_,y,_,bj,_,row,eq⟩ := ar.shrink left
  obtain ⟨P,g⟩ := h.bank f β
  refine ⟨β,P,g,bj,?_⟩
  intro κ kd
  have high : playRow V G.C A₀ (V.app W τ) j (plusThree V j) U D T :=
    ⟨left.height,left.localRank,fun _ w => left.contains _ (ar.contain.1 _ w),left.point,left.truth,
      fun _ _ cc az => left.reads _ _ cc (ar.contain.2 _ az)⟩
  obtain ⟨H',diag,_⟩ := base.expose l.1 a₀.levelsOk high
  obtain ⟨J₁,a₁⟩ := enduringTests.make a₀.levelsOk (V.app W τ) T (V.ordered X f) c
  obtain ⟨Z',i₁,z',r₁,t₁⟩ := jointMark.third l.1 a₀.levelsOk diag.bound a₀.rankMap a₁.1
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
  exact ⟨μ,N,Z',k,⟨bj,md,
    (h.reply _ _ _).mpr ⟨h.words _ _ nw m,sm,below_top b₀,y,_,_,μ,N,_,_,_,rfl,rfl,rfl,rfl,rfl,
      row.fragment a₀.levelsOk md clip⟩,
    (h.reply _ _ _).mpr ⟨h.words _ _ nw m,sm,at_top _ _,oj.1 _ gj _ ar.small,_,_,μ,N,_,_,_,rfl,rfl,rfl,rfl,rfl,
      high.fragment a₀.levelsOk md narrow⟩,
    R,T,U₁,D₁,U,D,U',D',Z',row,high,read _ _ md clip,
    ar.large.realize l.1 a₀.levelsOk md left right full,law,law.stretch d₀ diag z'⟩,
    sym,nk,law,U,D,T,J₁,i₁,high,narrow,a₁,z'.small,r₁,t₁⟩

end IU13B2.Dyadic.InternalTree.Loom
