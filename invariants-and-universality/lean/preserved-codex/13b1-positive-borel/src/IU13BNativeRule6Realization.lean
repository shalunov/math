import IU13BNativeRule6ActualExceeds

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

/-- Read the token's own language, payload and arity. At the requested
rank the finite tuple is a restriction of one full assignment. The
biconditional below is the full typeTruth clause, including negative
information. The supplied Sats table still has to be authenticated by
the corresponding ranked satisfaction frames. -/
def NativeRule6RankRealized (V : ZFCModel.{0})
    (Ω Rank Arity Lang Payload Sats u r : V.obj) : Prop :=
  ∃ ν Low q C T S g args,
    r = V.ordered ν args ∧ V.atPair Rank ν Low ∧
    V.atPair Arity u q ∧ V.mem q Ω ∧ V.atPair Lang u C ∧ V.atPair Payload u T ∧
    V.atPair Sats ν S ∧ V.Map g Ω Low ∧ V.Map args q Low ∧
    (∀ i x, V.mem i q → V.atPair args i x → V.atPair g i x) ∧
    ∀ c, V.mem c T ↔ V.mem c C ∧ V.atPair S c g

/-- The two relations are constructed once over the entire supplied
stock of tokens and ranks. The tuple stock uses a product, so its
graphs need not be elements of their respective realization ranks. -/
theorem native_rule6_rank_tables (V : ZFCModel.{0})
    (Tokens Ranks Top Rank Arity Domain Lang Payload Sats : V.obj) :
    ∃ Cells Pairs Real E,
      V.Product V.omega Top Cells ∧ V.Product Ranks (V.power Cells) Pairs ∧
      V.Rel Tokens Pairs Real
        (NativeRule6RankRealized V V.omega Rank Arity Lang Payload Sats) ∧
      V.Rel Tokens Tokens E (NativeActualRankExceeds V Arity Domain Rank Real) := by
  obtain ⟨Cells,cs⟩ := V.cartesian V.omega Top
  obtain ⟨Pairs,ps⟩ := V.cartesian Ranks (V.power Cells)
  obtain ⟨Real,r⟩ := V.relate Tokens Pairs
    (push V.omega (push Rank (push Arity (push Lang (push Payload (V.env Sats))))))
    (fun s => NativeRule6RankRealized V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold NativeRule6RankRealized; sets16410)
  obtain ⟨E,e⟩ := native_actual_rank_exceeds_graph V Tokens Tokens Arity Domain Rank Real
  exact ⟨Cells,Pairs,Real,E,cs,ps,r,e⟩

/-- Construct the actual finite tuple and its realization entry from
the ranked truth of the token. No limit-rank closure is used. -/
theorem native_rule6_realization_of_truth
    {Tokens Ranks Top Rank Arity Lang Payload Sats Cells Pairs Real
      u q ν Low C T S g : V.obj}
    (cells : V.Product V.omega Top Cells) (pairs : V.Product Ranks (V.power Cells) Pairs)
    (real : V.Rel Tokens Pairs Real
      (NativeRule6RankRealized V V.omega Rank Arity Lang Payload Sats))
    (ut : V.mem u Tokens) (qw : V.mem q V.omega) (νr : V.mem ν Ranks)
    (low : V.sub Low Top) (rank : V.atPair Rank ν Low)
    (arity : V.atPair Arity u q) (lang : V.atPair Lang u C) (row : V.atPair Payload u T)
    (sat : V.atPair Sats ν S) (gm : V.Map g V.omega Low)
    (truth : ∀ c, V.mem c T ↔ V.mem c C ∧ V.mem (V.ordered c g) S) :
    ∃ a, V.Map a q Low ∧ (∀ i, V.mem i q → V.app a i = V.app g i) ∧
      V.atPair Real u (V.ordered ν a) := by
  obtain ⟨a,r⟩ := V.relate q Low (V.env g)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change V.Rel q Low a (fun i x => V.atPair g i x) at r
  have sub := V.omega_ord.1 _ qw
  obtain ⟨am,read⟩ := r.map (fun i hi =>
    ⟨_,(gm.2 _ (sub _ hi)).1,(gm.2 _ (sub _ hi)).2,fun _ _ h => (map_at gm h).symm⟩)
  have cut : V.mem a (V.power Cells) := by
    apply (V.laws.power_spec _ _).mpr
    intro z hz
    obtain ⟨i,hi,eq⟩ := am.1 _ hz
    exact (cells _).mpr ⟨i,_,sub _ hi,low _ (am.2 _ hi).1,eq⟩
  have entry := (pairs _).mpr ⟨ν,a,νr,cut,rfl⟩
  refine ⟨a,am,fun i hi => (map_at gm (read _ hi)).symm,(real.2 _ _ ut entry).mpr ?_⟩
  exact ⟨ν,Low,q,C,T,S,g,a,rfl,rank,arity,qw,lang,row,sat,gm,am,
    fun _ _ hi h => (r.2 _ _ hi (pair_domain am h).2).mp h,truth⟩

/-- Two exact ranked truth rows, on the actual shorter and longer
assignments, suffice for the Exceeds entry. Every old value lies in
the lower rank because it is an earlier or the final value of the
new assignment. In particular no separate old-tuple bound, Real edge,
or Exceeds edge is an input. -/
theorem native_rule6_successor_from_truth
    {Tokens Ranks Top Rank Arity Domain Lang Payload Sats Cells Pairs Real E
      u w n κ τ ν η Low High C₀ C₁ T₀ T₁ S₀ S₁ g h : V.obj}
    (cells : V.Product V.omega Top Cells) (pairs : V.Product Ranks (V.power Cells) Pairs)
    (real : V.Rel Tokens Pairs Real
      (NativeRule6RankRealized V V.omega Rank Arity Lang Payload Sats))
    (ext : V.Rel Tokens Tokens E (NativeActualRankExceeds V Arity Domain Rank Real))
    (uu : V.mem u Tokens) (ww : V.mem w Tokens) (nw : V.mem n V.omega)
    (uA : V.atPair Arity u (V.succ (V.succ n))) (wA : V.atPair Arity w (V.succ n))
    (uD : V.atPair Domain u τ) (wD : V.atPair Domain w κ) (lt : V.mem κ τ)
    (on : V.Ordinal ν) (oe : V.Ordinal η) (rankGap : V.mem (V.succ ν) η)
    (νr : V.mem ν Ranks) (ηr : V.mem η Ranks)
    (low : V.sub Low Top) (high : V.sub High Top)
    (newRank : V.atPair Rank ν Low) (oldRank : V.atPair Rank η High)
    (wC : V.atPair Lang w C₀) (wT : V.atPair Payload w T₀) (oldSat : V.atPair Sats η S₀)
    (uC : V.atPair Lang u C₁) (uT : V.atPair Payload u T₁) (newSat : V.atPair Sats ν S₁)
    (gm : V.Map g V.omega High) (hm : V.Map h V.omega Low)
    (oldTruth : ∀ c, V.mem c T₀ ↔ V.mem c C₀ ∧ V.mem (V.ordered c g) S₀)
    (newTruth : ∀ c, V.mem c T₁ ↔ V.mem c C₁ ∧ V.mem (V.ordered c h) S₁)
    (prior : ∀ i, V.mem i n → V.app g i = V.app h i)
    (sameLast : V.app g n = V.app h (V.succ n)) :
    V.atPair E u w := by
  have pw := V.laws.infinity.1.2 _ nw
  have qw := V.laws.infinity.1.2 _ pw
  obtain ⟨a,am,ar,ra⟩ := native_rule6_realization_of_truth cells pairs real ww pw ηr
    high oldRank wA wC wT oldSat gm oldTruth
  obtain ⟨b,bm,br,rb⟩ := native_rule6_realization_of_truth cells pairs real uu qw νr
    low newRank uA uC uT newSat hm newTruth
  have na : V.mem n (V.succ n) := (V.mem_succ _ _).mpr (.inr rfl)
  have nb : V.mem (V.succ n) (V.succ (V.succ n)) := (V.mem_succ _ _).mpr (.inr rfl)
  have first (i) (hi : V.mem i n) : V.app a i = V.app b i :=
    (ar i ((V.mem_succ _ _).mpr (.inl hi))).trans
      ((prior _ hi).trans (br i ((V.mem_succ _ _).mpr
        (.inl ((V.mem_succ _ _).mpr (.inl hi))))).symm)
  have last : V.app a n = V.app b (V.succ n) :=
    (ar _ na).trans (sameLast.trans (br _ nb).symm)
  have small : V.Map a (V.succ n) Low := by
    refine ⟨am.1,fun i hi => ⟨?_,(am.2 _ hi).2⟩⟩
    rcases (V.mem_succ _ _).mp hi with inn | eq
    · rw [first _ inn]
      exact (bm.2 _ ((V.mem_succ _ _).mpr (.inl hi))).1
    · subst i
      rw [last]
      exact (bm.2 _ nb).1
  exact native_rule6_successor_arity_exceeds ext uu ww uA wA uD wD lt on oe rankGap newRank
    small bm first last ra rb

end IU13B1.RankClock
