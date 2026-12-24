import PrintedAnchoredPlacement

open Set Function MeasureTheory Order
namespace InvariantsUniversality.Chapter4.Interval
noncomputable section
universe u
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 450000

section TypedPathGuard
variable {b : Ordinal.{u}} [Countable (Rank b)]

/-- The book's optional stronger typing convention: the path's
integer type and its position already fix the rank, or the blank.
The second raw factor supplies a slot at each nonblank term. -/
def typedPlacementPathAdapter
    (schema : ∀ q : Rank b, ℕ→ℕ→Option (Before q))
    (x : RawAugmentedPlacement b) : RawAugmentedPlacement b :=
  (x.1,fun q i=>((x.2 q i).1,fun n=>
    match schema q (x.2 q i).1 n with
    | none => 0
    | some p => pathRefEncode q (p,((x.2 q i).2 n))))

theorem typedPlacementPathAdapter_measurable
    (schema : ∀ q : Rank b, ℕ→ℕ→Option (Before q)) :
    Measurable (typedPlacementPathAdapter schema) := by
  refine measurable_fst.prodMk ?_
  apply measurable_pi_iff.2
  intro q
  apply measurable_pi_iff.2
  intro i
  refine (actualPlacementWord_header_measurable q i).prodMk ?_
  apply measurable_pi_iff.2
  intro n
  let f : ℕ×ℕ → ℕ := fun h=>
    match schema q h.1 n with
    | none => 0
    | some p => pathRefEncode q (p,h.2)
  exact (measurable_of_countable f).comp ((actualPlacementWord_header_measurable q i).prodMk
    (actualPlacementWord_rawTerm_measurable q i n))

theorem typedPlacementPathAdapter_header
    (schema : ∀ q : Rank b, ℕ→ℕ→Option (Before q)) (x : RawAugmentedPlacement b)
    (q : Rank b) (i : ℕ) :
    (actualPlacementWord (typedPlacementPathAdapter schema x) q i).1=(x.2 q i).1 := rfl

theorem typedPlacementPathAdapter_term
    (schema : ∀ q : Rank b, ℕ→ℕ→Option (Before q)) (x : RawAugmentedPlacement b)
    (q : Rank b) (i n : ℕ) :
    (actualPlacementWord (typedPlacementPathAdapter schema x) q i).2 n =
      (schema q (x.2 q i).1 n).map (fun p=>(p,(x.2 q i).2 n)) := by
  unfold actualPlacementWord typedPlacementPathAdapter
  change pathRefDecode q (match schema q (x.2 q i).1 n with
    | none=>0
    | some p=>pathRefEncode q (p,(x.2 q i).2 n)) = _
  cases schema q (x.2 q i).1 n with
  | none => exact pathRefDecode_zero q
  | some p => exact pathRefDecode_encode q _
end TypedPathGuard

section PlacementCutGuard
variable {a b γ : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
    (hc : Countable (Iio a)) (put : Rank b→Rank a) [Countable (Rank b)]
    (hi : StrictMono put) (hLower : ∀ q : Rank b,γ≤(put q).1)
    (pathRanks : Set (Rank b))
    (hPaths : ∀ q : Rank b,0<q.1 → IsSuccLimit (put q).1 → q∈pathRanks)

theorem printed_anchored_placement_literal_cut
    (pre : RawPrefix (printedDiagramSpec S) γ)
    (good : goodAnchoring (printedDiagramSpec S) γ (completeRawPrefix (printedDiagramSpec S) pre))
    (x y : RawAugmentedPlacement b) (c : Ordinal.{u}) :
    let B := printedPlacementAlphabet S hc put hi hLower pathRanks hPaths
    let base := completeRawPrefix (printedDiagramSpec S) pre
    Prefix (printedDiagramSpec S) c (B.place base good x) (B.place base good y) ↔
      ∀ q : Rank b,(put q).1<c →
        PlacementRosterLe (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y) q ∧
        PlacementRosterLe (interpretedPlacement pathRanks y) (interpretedPlacement pathRanks x) q := by
  let B := printedPlacementAlphabet S hc put hi hLower pathRanks hPaths
  let base := completeRawPrefix (printedDiagramSpec S) pre
  change Prefix (printedDiagramSpec S) c (B.place base good x) (B.place base good y) ↔ _
  constructor
  · intro H q hq
    have h := H (put q) hq
    refine ⟨?_,?_⟩
    · have hh := B.symbols_of_raw_roster_le base good L hc x y (put q) (hLower q) h.1
      exact (scheduledAlphabet_oneway_iff put _ _ (put q)).1 hh q le_rfl
    · have hSwap : RawRosterLe (printedDiagramSpec S) (B.place base good y) (B.place base good x) (put q) := by
        intro j
        obtain ⟨i,hi⟩ := h.2 j
        have hh : VertexComparison (printedDiagramSpec S) id (put q) (B.place base good x,i) (B.place base good y,j) := hi
        exact ⟨i,(readsFullVertex L hc (printedDiagramSpec S) (put q)).equivalence.symm hh⟩
      have hh := B.symbols_of_raw_roster_le base good L hc y x (put q) (hLower q) hSwap
      exact (scheduledAlphabet_oneway_iff put _ _ (put q)).1 hh q le_rfl
  · intro H r hr
    constructor
    · apply B.raw_roster_le_of_symbols base good L hc x y r
      intro s hs _
      exact (scheduledAlphabet_oneway_iff put _ _ s).2 (fun q hq=>(H q (hq.trans_lt (hs.trans_lt hr))).1)
    · intro j
      obtain ⟨i,hi'⟩ := B.raw_roster_le_of_symbols base good L hc y x r (fun s hs _=>
        (scheduledAlphabet_oneway_iff put _ _ s).2 (fun q hq=>(H q (hq.trans_lt (hs.trans_lt hr))).2)) j
      have hh : VertexComparison (printedDiagramSpec S) id r (B.place base good y,j) (B.place base good x,i) := hi'
      exact ⟨i,(readsFullVertex L hc (printedDiagramSpec S) r).equivalence.symm hh⟩

end PlacementCutGuard
#print axioms typedPlacementPathAdapter_measurable
#print axioms typedPlacementPathAdapter_term
#print axioms printed_anchored_placement_literal_cut
section OriginalTypedSource
variable {b : Ordinal.{u}} [Countable (Rank b)]
    (schema : ∀ q : Rank b, ℕ→ℕ→Option (Before q))
    (pathRanks : Set (Rank b))

/-- The original path mode carries just its type and the slots of
nonblank prescribed positions. Redundant array fields are fixed
defaults, so the representation adds no extra choices. -/
structure IsLiteralTypedSource (z : RawAugmentedPlacement b) : Prop where
  records_unused : ∀ q : Rank b,q∈pathRanks → z.1 q=fun _ _=>false
  paths_unused : ∀ q : Rank b,q∉pathRanks → z.2 q=fun _=>(0,fun _=>0)
  blank_unused : ∀ (q : Rank b) i n, schema q (z.2 q i).1 n=none → (z.2 q i).2 n=0

abbrev LiteralTypedPlacementSource :=
  {z : RawAugmentedPlacement b // IsLiteralTypedSource schema pathRanks z}

def literalSourceToAugmented (x : LiteralTypedPlacementSource schema pathRanks) :
    RawAugmentedPlacement b :=
  typedPlacementPathAdapter schema x.val

theorem literalSourceToAugmented_measurable :
    Measurable (literalSourceToAugmented schema pathRanks) :=
  (typedPlacementPathAdapter_measurable schema).comp measurable_subtype_coe

theorem literalSourceToAugmented_injective :
    Injective (literalSourceToAugmented schema pathRanks) := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · have he := congrArg (fun z : RawAugmentedPlacement b=>z.1) h
    exact he
  · funext q i
    have e := congrArg (fun z : RawAugmentedPlacement b=>(z.2 q i).1) h
    change (x.val.2 q i).1=(y.val.2 q i).1 at e
    apply Prod.ext e
    funext n
    cases E : schema q (x.val.2 q i).1 n with
    | none =>
      exact (x.prop.blank_unused q i n E).trans (y.prop.blank_unused q i n (e ▸ E)).symm
    | some p =>
      have e' : schema q (y.val.2 q i).1 n=some p := e ▸ E
      have v := congrArg (fun z : RawAugmentedPlacement b=>(z.2 q i).2 n) h
      simp only [literalSourceToAugmented,typedPlacementPathAdapter,E,e'] at v
      exact congrArg Prod.snd (pathRefEncode_injective q v)

def literalRawTerm (x : LiteralTypedPlacementSource schema pathRanks)
    (q : Rank b) (i n : ℕ) : Option (PlacementReference q) :=
  (schema q (x.val.2 q i).1 n).map (fun p=>(p,(x.val.2 q i).2 n))

def literalTermMatch {q : Rank b} (prev : ∀ _p : Before q,ℕ→ℕ→Prop) :
    Option (PlacementReference q)→Option (PlacementReference q)→Prop
  | none,none => True
  | some u,some v => PlacementReference.Match prev u v
  | _,_ => False

/-- Compare the original literal input recursively: record membership
at ordinary ranks and actual typed path values at path ranks. This
definition does not mention an interpreted or a target diagram. -/
def literalSourceLetterEq (x y : LiteralTypedPlacementSource schema pathRanks)
    (q : Rank b) : ℕ→ℕ→Prop := by
  classical
  exact (placementRankWF b).fix (fun q prev i j=>
    if q∈pathRanks then (x.val.2 q i).1=(y.val.2 q j).1 ∧
      ∀ n,literalTermMatch (fun p=>prev p.1 p.2)
        (literalRawTerm schema pathRanks x q i n) (literalRawTerm schema pathRanks y q j n)
    else PlacementRecord.Mutual (fun p=>prev p.1 p.2) (x.val.1 q i) (y.val.1 q j)) q

theorem literalSourceLetterEq_unfold (x y : LiteralTypedPlacementSource schema pathRanks)
    (q : Rank b) (i j : ℕ) :
    literalSourceLetterEq schema pathRanks x y q i j ↔
      @ite Prop (q∈pathRanks) (Classical.propDecidable _) ((x.val.2 q i).1=(y.val.2 q j).1 ∧
        ∀ n,literalTermMatch (fun p=>literalSourceLetterEq schema pathRanks x y p.1)
          (literalRawTerm schema pathRanks x q i n) (literalRawTerm schema pathRanks y q j n))
        (PlacementRecord.Mutual (fun p=>literalSourceLetterEq schema pathRanks x y p.1)
          (x.val.1 q i) (y.val.1 q j)) := by
  classical
  unfold literalSourceLetterEq
  rw [WellFounded.fix_eq]

theorem literalSourceLetterEq_interpreted (x y : LiteralTypedPlacementSource schema pathRanks) :
    ∀ (q : Rank b) (i j : ℕ),literalSourceLetterEq schema pathRanks x y q i j ↔
      placementLetterEq
        (interpretedPlacement pathRanks (literalSourceToAugmented schema pathRanks x))
        (interpretedPlacement pathRanks (literalSourceToAugmented schema pathRanks y)) q i j := by
  classical
  let u := literalSourceToAugmented schema pathRanks x
  let v := literalSourceToAugmented schema pathRanks y
  let U := interpretedPlacement pathRanks u
  let V := interpretedPlacement pathRanks v
  intro q
  induction q using (placementRankWF b).induction with
  | h q ih =>
    intro i j
    have hp : (fun p : Before q=>literalSourceLetterEq schema pathRanks x y p.1) =
        (fun p : Before q=>placementLetterEq U V p.1) := by
      funext p a b
      exact propext (ih p.1 p.2 a b)
    change literalSourceLetterEq schema pathRanks x y q i j ↔ placementLetterEq U V q i j
    rw [literalSourceLetterEq_unfold,hp]
    by_cases H : q∈pathRanks
    · rw [ite_eq_left H,show placementLetterEq U V q i j ↔ _ from
        interpretedPlacement_word_compare pathRanks u v H i j]
      have hi : (actualPlacementWord u q i).1=(x.val.2 q i).1 :=
        typedPlacementPathAdapter_header schema x.val q i
      have hj : (actualPlacementWord v q j).1=(y.val.2 q j).1 :=
        typedPlacementPathAdapter_header schema y.val q j
      rw [hi,hj]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro n
      rw [show (actualPlacementWord u q i).2 n=literalRawTerm schema pathRanks x q i n from
        typedPlacementPathAdapter_term schema x.val q i n,
        show (actualPlacementWord v q j).2 n=literalRawTerm schema pathRanks y q j n from
        typedPlacementPathAdapter_term schema y.val q j n]
      cases literalRawTerm schema pathRanks x q i n <;>
        cases literalRawTerm schema pathRanks y q j n <;> rfl
    · rw [ite_eq_right H,placementLetterEq_unfold]
      have eU : U q i=x.val.1 q i := by
        funext z
        simp [U,u,interpretedPlacement,H,literalSourceToAugmented,typedPlacementPathAdapter]
      have eV : V q j=y.val.1 q j := by
        funext z
        simp [V,v,interpretedPlacement,H,literalSourceToAugmented,typedPlacementPathAdapter]
      rw [eU,eV]

def LiteralSourceRosterLe (x y : LiteralTypedPlacementSource schema pathRanks)
    (q : Rank b) : Prop :=
  ∀ i,∃ j,literalSourceLetterEq schema pathRanks x y q i j

theorem literalSourceRosterLe_interpreted (x y : LiteralTypedPlacementSource schema pathRanks)
    (q : Rank b) :
    LiteralSourceRosterLe schema pathRanks x y q ↔
      PlacementRosterLe
        (interpretedPlacement pathRanks (literalSourceToAugmented schema pathRanks x))
        (interpretedPlacement pathRanks (literalSourceToAugmented schema pathRanks y)) q := by
  simp only [LiteralSourceRosterLe,PlacementRosterLe,literalSourceLetterEq_interpreted]

def LiteralSourceFirstDifference (x y : LiteralTypedPlacementSource schema pathRanks)
    (q : Rank b) : Prop :=
  (∀ s : Rank b,s.1<q.1 → LiteralSourceRosterLe schema pathRanks x y s ∧
      LiteralSourceRosterLe schema pathRanks y x s) ∧
    ¬ (LiteralSourceRosterLe schema pathRanks x y q ∧ LiteralSourceRosterLe schema pathRanks y x q)

theorem literalSourceFirstDifference_interpreted (x y : LiteralTypedPlacementSource schema pathRanks)
    (q : Rank b) : LiteralSourceFirstDifference schema pathRanks x y q ↔
      PlacementFirstDifference (interpretedPlacement pathRanks (literalSourceToAugmented schema pathRanks x))
        (interpretedPlacement pathRanks (literalSourceToAugmented schema pathRanks y)) q := by
  simp only [LiteralSourceFirstDifference,PlacementFirstDifference,literalSourceRosterLe_interpreted]

theorem rawAugmentedPlacement_standardBorel : StandardBorelSpace (RawAugmentedPlacement b) := by
  haveI (q : Rank b) : StandardBorelSpace (PlacementRecord q→Bool) := inferInstance
  haveI : StandardBorelSpace (RawPlacementPresentation b) := inferInstance
  exact inferInstance

theorem literalTypedPlacementSource_measurableSet :
    MeasurableSet {z : RawAugmentedPlacement b | IsLiteralTypedSource schema pathRanks z} := by
  classical
  have hR (q : Rank b) : MeasurableSet {z : RawAugmentedPlacement b |
      q∈pathRanks → z.1 q=fun _ _=>false} := by
    by_cases hq : q∈pathRanks
    · simp only [hq,true_implies]
      have m : Measurable (fun z : RawAugmentedPlacement b=>z.1 q) :=
        (measurable_pi_apply q).comp measurable_fst
      exact m (MeasurableSet.singleton (fun _ _=>false))
    · simp [hq]
  have hP (q : Rank b) : MeasurableSet {z : RawAugmentedPlacement b |
      q∉pathRanks → z.2 q=fun _=>(0,fun _=>0)} := by
    by_cases hq : q∈pathRanks
    · simp [hq]
    · simp only [hq,not_false_eq_true,true_implies]
      have m : Measurable (fun z : RawAugmentedPlacement b=>z.2 q) :=
        (measurable_pi_apply q).comp measurable_snd
      exact m (MeasurableSet.singleton (fun _=>(0,fun _=>0)))
  have hB (q : Rank b) (i n : ℕ) : MeasurableSet {z : RawAugmentedPlacement b |
      schema q (z.2 q i).1 n=none → (z.2 q i).2 n=0} := by
    have hA : MeasurableSet {z : RawAugmentedPlacement b | schema q (z.2 q i).1 n=none} :=
      (actualPlacementWord_header_measurable q i)
        ((Set.to_countable {k : ℕ | schema q k n=none}).measurableSet)
    have hZ : MeasurableSet {z : RawAugmentedPlacement b | (z.2 q i).2 n=0} :=
      (actualPlacementWord_rawTerm_measurable q i n) (MeasurableSet.singleton 0)
    convert hA.compl.union hZ using 1
    ext z
    simp only [mem_ofPred_eq,mem_union,mem_compl_iff]
    exact imp_iff_not_or
  convert (MeasurableSet.iInter hR).inter ((MeasurableSet.iInter hP).inter
    (MeasurableSet.iInter fun q=>MeasurableSet.iInter fun i=>MeasurableSet.iInter (hB q i))) using 1
  ext z
  simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
  exact ⟨fun h=>⟨h.records_unused,h.paths_unused,h.blank_unused⟩,
    fun ⟨h₁,h₂,h₃⟩=>⟨h₁,h₂,h₃⟩⟩

theorem literalSourceToAugmented_measurableEmbedding :
    MeasurableEmbedding (literalSourceToAugmented schema pathRanks) := by
  letI : StandardBorelSpace (RawAugmentedPlacement b) := rawAugmentedPlacement_standardBorel
  letI : StandardBorelSpace (LiteralTypedPlacementSource schema pathRanks) :=
    (literalTypedPlacementSource_measurableSet schema pathRanks).standardBorel
  let T := upgradeStandardBorel (RawAugmentedPlacement b)
  letI : TopologicalSpace (RawAugmentedPlacement b) := T.toTopologicalSpace
  letI : PolishSpace (RawAugmentedPlacement b) := T.toPolishSpace
  letI : BorelSpace (RawAugmentedPlacement b) := T.toBorelSpace
  letI : MeasurableSpace.CountablyGenerated (RawAugmentedPlacement b) := BorelSpace.countablyGenerated
  letI : MeasurableSpace.SeparatesPoints (RawAugmentedPlacement b) := OpensMeasurableSpace.separatesPoints
  exact (literalSourceToAugmented_measurable schema pathRanks).measurableEmbedding
    (literalSourceToAugmented_injective schema pathRanks)

#print axioms literalSourceToAugmented_measurableEmbedding

end OriginalTypedSource
#print axioms literalSourceToAugmented_injective
#print axioms literalSourceToAugmented_measurable
#print axioms literalSourceFirstDifference_interpreted

section PrintedLiteralSourceEndpoint
variable {a b γ : Ordinal.{u}} {L : LadderSystem.{u}}
  (S : PrintedSchedule L a) (hc : Countable (Iio a))
  (put : Rank b→Rank a) [Countable (Rank b)] (hi : StrictMono put)
  (hLower : ∀ q : Rank b,γ≤(put q).1)
  (schema : ∀ q : Rank b,ℕ→ℕ→Option (Before q))
  (pathRanks : Set (Rank b))
  (hPaths : ∀ q : Rank b,0<q.1 → IsSuccLimit (put q).1 → q∈pathRanks)

include hc hi hLower hPaths in
theorem printed_anchored_placement_original_typed_source
    (hγa : γ≤a) (pre : RawPrefix (printedDiagramSpec S) γ)
    (good : goodAnchoring (printedDiagramSpec S) γ
      (completeRawPrefix (printedDiagramSpec S) pre)) :
    ∃ f : LiteralTypedPlacementSource schema pathRanks→Diagram (printedDiagramSpec S),
      Measurable f ∧
      (∀ x (r : Rank a) (hr : r.1<γ),f x r=pre ⟨r,hr⟩) ∧
      ∀ (x y : LiteralTypedPlacementSource schema pathRanks) (q : Rank b),
        LiteralSourceFirstDifference schema pathRanks x y q →
        Prefix (printedDiagramSpec S) (put q).1 (f x) (f y) ∧
          (¬ (RawRosterLe (printedDiagramSpec S) (f x) (f y) (put q) ∧
              RawRosterLe (printedDiagramSpec S) (f y) (f x) (put q))) ∧
          (RawRosterLe (printedDiagramSpec S) (f x) (f y) (put q) ↔
            LiteralSourceRosterLe schema pathRanks x y q) ∧
          (RawRosterLe (printedDiagramSpec S) (f y) (f x) (put q) ↔
            LiteralSourceRosterLe schema pathRanks y x q) := by
  let adapt := literalSourceToAugmented schema pathRanks
  obtain ⟨F,mF,hPre,hDiff⟩ := printed_anchored_placement S hc put hi hLower pathRanks hPaths hγa pre good
  refine ⟨F ∘ adapt,mF.comp (literalSourceToAugmented_measurable schema pathRanks),fun x r hr=>
    hPre (adapt x) r hr,fun x y q H=>?_⟩
  have h := hDiff (adapt x) (adapt y) q
    ((literalSourceFirstDifference_interpreted schema pathRanks x y q).1 H)
  exact ⟨h.1,h.2.1,h.2.2.1.trans (literalSourceRosterLe_interpreted schema pathRanks x y q).symm,
    h.2.2.2.trans (literalSourceRosterLe_interpreted schema pathRanks y x q).symm⟩

end PrintedLiteralSourceEndpoint
#print axioms printed_anchored_placement_original_typed_source

end
end InvariantsUniversality.Chapter4.Interval
