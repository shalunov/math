import IUPrintedErasureRecordSemanticsStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

variable {b : Ordinal.{u}} [Countable (Rank b)] {r : Rank b}
variable {X : Type v} [MeasurableSpace X]

private theorem measAll {ι : Type*} [Countable ι] (p : ι→X→Prop)
    (h : ∀ i,MeasurableSet {x | p i x}) : MeasurableSet {x | ∀ i,p i x} := by
  have e : {x | ∀ i,p i x}=⋂ i,{x | p i x} := by ext x; simp
  rw [e]
  exact MeasurableSet.iInter h

private theorem measImp (A B : X→Prop) (ha : MeasurableSet {x | A x})
    (hb : MeasurableSet {x | B x}) : MeasurableSet {x | A x→B x} := by
  have e : {x | A x→B x}={x | A x}ᶜ∪{x | B x} := by ext x; exact imp_iff_not_or
  rw [e]
  exact ha.compl.union hb

omit [Countable (Rank b)] in
theorem referenceMatch_measurable (V : X→(∀ _q : Before r,ℕ→ℕ→Prop))
    (h : ∀ q i j,MeasurableSet {x | V x q i j}) (a b : PlacementReference r) :
    MeasurableSet {x | PlacementReference.Match (V x) a b} := by
  by_cases he : a.1=b.1
  · simpa [PlacementReference.Match,he] using h a.1 a.2 b.2
  · simp [PlacementReference.Match,he]

omit [Countable (Rank b)] in
theorem recordMatch_measurable (V : X→(∀ _q : Before r,ℕ→ℕ→Prop))
    (h : ∀ q i j,MeasurableSet {x | V x q i j}) (a b : PlacementRecord r) :
    MeasurableSet {x | PlacementRecord.Match (V x) a b} := by
  have H (l m : List (PlacementReference r)) :
      MeasurableSet {x | List.Forall₂ (PlacementReference.Match (V x)) l m} := by
    induction l generalizing m with
    | nil =>
      cases m with
      | nil => simp
      | cons m t => simp
    | cons q l ih =>
      cases m with
      | nil => simp
      | cons t m =>
        have eq : {x | List.Forall₂ (PlacementReference.Match (V x)) (q::l) (t::m)} =
            {x | PlacementReference.Match (V x) q t} ∩ {x | List.Forall₂ (PlacementReference.Match (V x)) l m} :=
          Set.ext fun _=>List.forall₂_cons
        rw [eq]
        exact (referenceMatch_measurable V h q t).inter (ih m)
  by_cases e : a.1=b.1
  · simpa [PlacementRecord.Match,e] using H a.2 b.2
  · simp [PlacementRecord.Match,e]

omit [Countable (Rank b)] in
theorem raw_record_read_measurable {f : X→RawPlacementPresentation b} (h : Measurable f)
    (r : Rank b) (i : ℕ) (P : PlacementRecord r) : MeasurableSet {x | f x r i P=true} :=
  (measurableSet_singleton true).preimage ((measurable_pi_apply P).comp
    ((measurable_pi_apply i).comp ((measurable_pi_apply r).comp h)))

theorem letterEq_measurable {f g : X→RawPlacementPresentation b} (hf : Measurable f) (hg : Measurable g)
    (r : Rank b) : ∀ i j, MeasurableSet {x | placementLetterEq (f x) (g x) r i j} := by
  induction r using (placementRankWF b).induction with
  | h r ih =>
    intro i j
    let V (x : X) (q : Before r) := placementLetterEq (f x) (g x) q.1
    have hMatch (p q : PlacementRecord r) :
        MeasurableSet {x | PlacementRecord.Match (V x) p q} :=
      recordMatch_measurable V (fun t=>ih t.1 t.2) p q
    have front : MeasurableSet {x | ∀ p : PlacementRecord r, f x r i p=true →
        ∃ q : PlacementRecord r,g x r j q=true ∧ PlacementRecord.Match (V x) p q} :=
      measAll _ (fun p=>measImp _ _ (raw_record_read_measurable hf r i p)
        (measurableSet_exists_countable_readout _ (fun q=>(raw_record_read_measurable hg r j q).inter (hMatch p q))))
    have back : MeasurableSet {x | ∀ q : PlacementRecord r, g x r j q=true →
        ∃ p : PlacementRecord r,f x r i p=true ∧ PlacementRecord.Match (V x) p q} :=
      measAll _ (fun q=>measImp _ _ (raw_record_read_measurable hg r j q)
        (measurableSet_exists_countable_readout _ (fun p=>(raw_record_read_measurable hf r i p).inter (hMatch p q))))
    have eq : {x | placementLetterEq (f x) (g x) r i j} = _ := Set.ext fun x=>
      placementLetterEq_unfold (f x) (g x) r i j
    rw [eq]
    exact front.inter back

theorem normalizedMember_measurable {f : X→RawPlacementPresentation b} (hf : Measurable f)
    (r : Rank b) (i : ℕ) (P : PlacementRecord r) :
    MeasurableSet {x | normalizedMember (f x) r i P} :=
  measurableSet_exists_countable_readout _ (fun Q=>(raw_record_read_measurable hf r i Q).inter
    (recordMatch_measurable (fun x q=>placementLetterEq (f x) (f x) q.1)
      (fun q=>letterEq_measurable hf hf q.1) P Q))

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.letterEq_measurable
