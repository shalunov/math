import PrintedRawDyadicLotteryI844

open scoped Classical

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.ClassHitTests
noncomputable section

theorem budget_le_one (n : ℕ) : budget n≤1 := by
  unfold budget
  exact pow_le_one₀ (show (0:ℝ≥0∞)≤2⁻¹ from bot_le) (ENNReal.inv_le_one.mpr (by norm_num))

theorem budget_ne_top (n : ℕ) : budget n≠∞ :=
  ne_of_lt ((budget_le_one n).trans_lt ENNReal.one_lt_top)

theorem legalOffer_inhabited (n : ℕ) : ∃ L,legalOffer n L := by
  let C : ClopenCode := {[]}
  let L : DyadicOffer := ⟨0,fun _=>C⟩
  have e : C.carrier=univ := by simp [C,ClopenCode.carrier]
  exact ⟨L,fun t=>by
    simp only [dyadicMissRead,L,bitMiss,e,mem_univ,ite_true,Finset.sum_const_zero,pow_zero,zero_div]
    exact lotteryEps_pos n⟩

theorem lottery_support_inhabited (L : DyadicOffer) : ∃ C,lotterySupport L C :=
  ⟨L.2 (fun _=>false),⟨_,rfl⟩⟩

def possibleLotteryReply (s : LotteryII) (V : List DyadicOffer) (C : ClopenCode) : Prop :=
  ∃ L,legalOffer V.length L ∧ s (playPrefixLotteryII s V) L=C

/-- No finite inconsistent family of unproducible replies: its exact
compact price would create a legal finite dyadic demand forcing an
unproducible reply. -/
theorem lotteryII_compact_protect {Y : Type*} {q : Tape→QuotientCarrier Y}
    {τ : Measure (QuotientCarrier Y)} {s : LotteryII} (hs : WinningLotteryII q τ s)
    (V : List DyadicOffer) (hV : legalOfferPrefix V) :
    ∃ ρ : ProbabilityMeasure Tape,∀ C,¬possibleLotteryReply s V C→
      (ρ : Measure Tape) C.carrier≤1-budget (V.length+1) := by
  let P := {C : ClopenCode | ¬possibleLotteryReply s V C}
  rcases clopen_compact_price_or_dyadic_offer P (lotteryEps V.length) with
    ⟨ρ,hρ⟩|⟨L,all,hL⟩
  · refine ⟨ρ,fun C h=>?_⟩
    have he := hρ ⟨C,h⟩
    change (budget (V.length+1)).toReal≤((ρ : Measure Tape) C.carrierᶜ).toReal at he
    have bdd := (ENNReal.toReal_le_toReal (budget_ne_top _) (measure_ne_top _ _)).mp he
    refine (ENNReal.le_sub_iff_add_le_right (budget_ne_top _) (budget_le_one _)).mpr ?_
    calc
      (ρ : Measure Tape) C.carrier+budget (V.length+1)
          ≤ (ρ : Measure Tape) C.carrier+(ρ : Measure Tape) C.carrierᶜ := add_le_add le_rfl bdd
      _ = 1 := measure_add_measure_compl C.carrier_clopen.1.measurableSet |>.trans measure_univ
  · obtain ⟨w,hw⟩ := hs.1 V hV L hL
    exact False.elim (all w ⟨L,hL,hw.symm⟩)

def prefixProtect {Y : Type*} {q : Tape→QuotientCarrier Y}
    {τ : Measure (QuotientCarrier Y)} {s : LotteryII} (hs : WinningLotteryII q τ s)
    (V : List DyadicOffer) (hV : legalOfferPrefix V) : ProbabilityMeasure Tape :=
  (lotteryII_compact_protect hs V hV).choose

theorem prefixProtect_spec {Y : Type*} {q : Tape→QuotientCarrier Y}
    {τ : Measure (QuotientCarrier Y)} {s : LotteryII} (hs : WinningLotteryII q τ s)
    (V : List DyadicOffer) (hV : legalOfferPrefix V) (C : ClopenCode)
    (h : ¬possibleLotteryReply s V C) :
    (prefixProtect hs V hV : Measure Tape) C.carrier≤1-budget (V.length+1) :=
  (lotteryII_compact_protect hs V hV).choose_spec C h

def lotteryPrefixIndex (V : List DyadicOffer) : ℕ := by
  let : Encodable (List DyadicOffer) := Encodable.ofCountable _
  exact Encodable.encode V

theorem lotteryPrefixIndex_inj : Injective lotteryPrefixIndex := by
  let : Encodable (List DyadicOffer) := Encodable.ofCountable _
  exact Encodable.encode_injective

theorem legalOfferPrefix_append {V : List DyadicOffer} (hV : legalOfferPrefix V)
    {L : DyadicOffer} (hL : legalOffer V.length L) :
    legalOfferPrefix (V++[L]) := by
  intro i
  by_cases h : i.val<V.length
  · have eq : (V++[L])[i.val]=V[i.val] := List.getElem_append_left h
    exact eq.symm ▸ hV ⟨i.val,h⟩
  · have le := i.isLt
    simp only [List.length_append,List.length_singleton] at le
    have e : i.val=V.length := by omega
    have eq : (V++[L])[i.val]=L := by
      rw [List.getElem_append_right (Nat.le_of_not_lt h)]
      simp [e]
    exact eq.symm ▸ (e.symm ▸ hL)

theorem offerPrefix_succ (V : ℕ→DyadicOffer) (n : ℕ) :
    offerPrefix V (n+1)=offerPrefix V n++[V n] := by
  unfold offerPrefix
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

def iterateOfferWord (next : List DyadicOffer→DyadicOffer) : ℕ→List DyadicOffer
  | 0 => []
  | n+1 => let V := iterateOfferWord next n; V++[next V]

theorem iterateOfferWord_length (next : List DyadicOffer→DyadicOffer) (n : ℕ) :
    (iterateOfferWord next n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterateOfferWord,List.length_append,List.length_singleton,ih]

theorem iterateOfferWord_replay (next : List DyadicOffer→DyadicOffer) (n : ℕ) :
    offerPrefix (fun k=>next (iterateOfferWord next k)) n=iterateOfferWord next n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [offerPrefix_succ,ih]
    rfl

def LocallyDeterminedSparseGames {Y : Type*} (q : Tape→QuotientCarrier Y)
    (τ : Measure (QuotientCarrier Y)) : Prop :=
  ∀ (A : Set Tape) (g : A→Baire),Continuous g→
    SparseTreeGameDetermined (fun T=>LargeRead q τ g (PathBody T))

/-- Complete support part of the printed second determinacy game: all
law-level decisions use actual compact raw witnesses, and the entire
length vector is produced on the arbitrary residual subspace. -/
theorem no_winning_lottery_II_of_pure {Y : Type*} (q : Tape→QuotientCarrier Y)
    (surj : Surjective q) (count : ∀ y,(q ⁻¹' {y}).Countable)
    (τ : Measure (QuotientCarrier Y)) [IsProbabilityMeasure τ] (none : NoRawHit q τ)
    (detRaw : RawTraceBudgetDetermined q) (detSparse : LocallyDeterminedSparseGames q τ)
    (pure : ∀ σ : Measure (QuotientCarrier Y),RawRepresented q σ→σ≤τ→σ=0) :
    ¬∃ s,WinningLotteryII q τ s := by
  rintro ⟨s,hs⟩
  have avoid := (printed_rawComparisons_8_4_2 q surj count detRaw τ).2 τ pure
  have witnesses (i : ℕ) : ∃ K : Set Tape,IsCompact K ∧ ClassSmall q τ K ∧
      ∀ V (hV : legalOfferPrefix V),lotteryPrefixIndex V=i→
        1-budget (V.length+1)<(prefixProtect hs V hV : Measure Tape) K := by
    by_cases e : ∃ V : List DyadicOffer,legalOfferPrefix V ∧ lotteryPrefixIndex V=i
    · obtain ⟨V,hV,hi⟩ := e
      obtain ⟨K,hK,hMass,hK0⟩ := avoid (prefixProtect hs V hV : Measure Tape)
        (budget (V.length+1)) (budget_pos _)
      refine ⟨K,hK,hK0,?_⟩
      intro W hW hW'
      obtain rfl := lotteryPrefixIndex_inj (hW'.trans hi.symm)
      exact hMass
    · refine ⟨∅,isCompact_empty,by simp [ClassSmall],?_⟩
      exact fun W hW h=>False.elim (e ⟨W,hW,h⟩)
  choose K cK sK mK using witnesses
  let A := avoidingDomain K
  let g : A→Baire := compactSeparationRead K cK
  have continuousG : Continuous g := compactSeparationRead_continuous K cK
  obtain ⟨h,bad⟩ := printed_bounding_on_full_classes_8_4_3 q surj count τ none g continuousG
    (detSparse A g continuousG)
  let chosen (V : List DyadicOffer) := compactCylinderCode (K (lotteryPrefixIndex V)) (h (lotteryPrefixIndex V))
  have could (V : List DyadicOffer) (hV : legalOfferPrefix V) : possibleLotteryReply s V (chosen V) := by
    by_contra hn
    have le := prefixProtect_spec hs V hV (chosen V) hn
    have mo : (prefixProtect hs V hV : Measure Tape) (K (lotteryPrefixIndex V))≤
        (prefixProtect hs V hV : Measure Tape) (chosen V).carrier :=
      measure_mono (compactCylinderCode_cover _ _)
    have lt := mK (lotteryPrefixIndex V) V hV rfl
    exact (not_lt_of_ge (mo.trans le)) lt
  let next (V : List DyadicOffer) : DyadicOffer :=
    if hV : legalOfferPrefix V then (could V hV).choose else (legalOffer_inhabited V.length).choose
  have ok (V : List DyadicOffer) (hV : legalOfferPrefix V) :
      legalOffer V.length (next V) ∧ s (playPrefixLotteryII s V) (next V)=chosen V := by
    simp only [next,dite_eq_left hV]
    exact (could V hV).choose_spec
  let W := iterateOfferWord next
  have val (n) : legalOfferPrefix (W n) := by
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih => exact legalOfferPrefix_append ih (ok _ ih).1
  let V (n : ℕ) := next (W n)
  have legal (n) : legalOffer n (V n) := by
    simpa only [W,iterateOfferWord_length] using (ok (W n) (val n)).1
  have reply (n) : actualLotteryII s V n=chosen (W n) := by
    unfold actualLotteryII V W
    rw [iterateOfferWord_replay]
    exact (ok _ (val n)).2
  have hinj : Injective (fun n=>lotteryPrefixIndex (W n)) := by
    intro n m e
    have lengths := congrArg List.length (lotteryPrefixIndex_inj e)
    simpa only [W,iterateOfferWord_length] using lengths
  apply hs.2 V legal
  refine classSmall_mono (classSmall_union (classSmall_iUnion sK) bad) ?_
  intro t ht
  by_contra hn
  have tA : t∈A := fun hu=>hn (Or.inl hu)
  let a : A := ⟨t,tA⟩
  have bounds : BaireEventuallyBelow (g a) h :=
    not_not.mp (fun h'=>hn (Or.inr ⟨a,h',rfl⟩))
  obtain ⟨j,hj⟩ := eventually_atTop.mp bounds
  have fin : {n | lotteryPrefixIndex (W n)<j}.Finite :=
    (Set.finite_lt_nat j).preimage hinj.injOn
  have ev := fin.eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at ev
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  obtain ⟨k,htk⟩ := mem_iUnion.mp (mem_iInter.mp ht N)
  let i := lotteryPrefixIndex (W (N+k))
  have hij : j ≤ i := le_of_not_gt (hN (N+k) (Nat.le_add_right _ _))
  have hm := compactSeparationRead_antimiss K cK a i (h i) (hj i hij)
  rw [reply (N+k)] at htk
  exact hm htk

/-- Lemma 8.4.4 at the original representative-level scope. The three
local determinacy premises refer to the exact budget, sparse-tree, and
finite dyadic lottery games, and not to any conclusion of a lemma. -/
theorem printed_positive_represented_part_8_4_4 {Y : Type*}
    (q : Tape→QuotientCarrier Y) (surj : Surjective q) (count : ∀ y,(q ⁻¹' {y}).Countable)
    (τ : Measure (QuotientCarrier Y)) [IsProbabilityMeasure τ] (none : NoRawHit q τ)
    (detRaw : RawTraceBudgetDetermined q) (detSparse : LocallyDeterminedSparseGames q τ)
    (detLottery : LotteryGameDetermined q τ) :
    ∃ σ : Measure (QuotientCarrier Y),RawRepresented q σ ∧ σ≤τ ∧ σ≠0 := by
  by_contra! pure
  rcases detLottery with hI|hII
  · exact no_winning_lottery_I q surj τ none hI
  · exact no_winning_lottery_II_of_pure q surj count τ none detRaw detSparse pure hII

end
end InvariantsUniversality.Chapter8.ClassHitTests
