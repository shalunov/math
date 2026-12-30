import B2SpanTape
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
variable {δ i j m n d e χ κ z r w t₀ I J E C : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}

theorem spanTape.no_split [Countable V.obj] (h : spanTape M π J I K L b W B i)
    (c : graphSpan V B i κ χ d) (s : stripLetters V κ γ A D)
    (w : V.Product V.omega χ ξ)
    (tree : rankTree V π γ κ K J A D T ∨ rankTree V π γ κ L I A D T)
    (fork : ∀ r, IU11121.Forcing.Refines O r p → ∃ t u, bitFork M r b t u) :
    ¬ splitTuple M γ T (oldLabel M V.empty) b p χ ξ := by
  rintro ⟨q,n,m,F,f,z,t,u,v,ρ,qp,nw,mw,a,fm,l,r,um,vm,s₁,s₂,hv,sp⟩
  obtain ⟨x,y,α,β,bf,lx,ry,ne⟩ := sp.bit (fun _ rq => fork _ (rq.trans qp))
  have first := bf.1.1
  have second := bf.2.1.1
  obtain ⟨_,_,_,_,code⟩ := h.codes first nw mw a fm
  have base := code.constants κ z t c.anchor first second
  let R := graphSeed V B i κ z t
  have init {a} (g : V.mem a i) : fixedAt V B R 0 a :=
    fixedAt.input (sharp_literal_constructible_all_ordinals V B (ord_mem c.anchor g))
      (.inl ⟨rfl,.inr (.inl g)⟩)
  have cap : fixedAt V B R 0 κ := fixedAt.input
    (sharp_literal_constructible_all_ordinals V B c.cap) (.inl ⟨rfl,.inr (.inr rfl)⟩)
  have nat := init c.above
  have emp := init (c.anchor.1 _ c.above _ V.laws.infinity.1.1)
  have one := init (c.anchor.1 _ c.above _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1))
  have letters := nat.product cap s.product
  have tc : fixedAt V B R 11 T := by
    rcases tree with t|t
    · exact t.fixed c.cap base.prefixMap base.keys base.first nat emp one cap s
    exact t.fixed c.cap base.prefixMap base.other base.second nat emp one cap s
  have zz : movesAt V B R 0 z t :=
    ⟨c.graph_data mw l,c.graph_data mw r,show R z t from .inr ⟨rfl,rfl⟩⟩
  have mv := s₁.pair a s.product fm (l.widen c.strip).1 (r.widen c.strip).1 um vm s₂
    ((init (c.anchor.1 _ c.above _ nw)).grow (by decide)) nat
    (init (c.anchor.1 _ c.above _ mw)) cap base.pattern (zz.grow (by decide))
    (marked_word B nw um w c.strip c.cap) (marked_word B nw vm w c.strip c.cap)
  have raw (z) (zc : sharpLiteralConstructible V B z) := rawRankRow.inside
    base.poset.1 base.edges.1 first second letters.1 tc.1 base.name.1 zc
  have sep : distinctHeights M γ T (oldLabel M V.empty) b x y u := ⟨_,_,ne,lx,ry⟩
  exact sep.not_same hv bf.1 bf.2.1 (raw u mv.1) (raw v mv.2.1)
    (base.rows letters tc nat emp mv (c.agree _ mw _ _ l r))

end IU13B2.Dyadic.InternalTree.Loom
