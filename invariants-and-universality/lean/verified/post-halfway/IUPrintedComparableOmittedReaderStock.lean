import IUPrintedComparableAnalyticChainStock
import IUPrintedErasureReaderStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory TopologicalSpace
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {b : Ordinal.{u}} {r : Rank b} [Countable (Rank b)]
variable {H : Set (RawPlacementPresentation b)}

def rosterWitnesses (H : Set (RawPlacementPresentation b)) (r : Rank b) (p : ShortRaw r) :
    Set (RawPlacementPresentation b×RawLetter r) :=
  {w | w.1∈H ∧ isPrefixRoster p w.1 ∧ ∃ i,w.2=readLetterOn p w.1 i}

theorem rosterWitnesses_analytic (hH : AnalyticSet H) (p : ShortRaw r) :
    AnalyticSet (rosterWitnesses H r p) := by
  let : BorelSpace (RawPlacementPresentation b) := inferInstance
  let : SecondCountableTopology (RawPlacementPresentation b) := inferInstance
  let : BorelSpace (RawLetter r) := inferInstance
  let : SecondCountableTopology (RawLetter r) := inferInstance
  obtain ⟨T,tT,pT,f,cf,hf⟩ := analyticSet_iff_exists_polishSpace_range.mp hH
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  let U : Set T := {z | isPrefixRoster p (f z)}
  have hU : MeasurableSet U := isPrefixRoster_measurable measurable_const cf.measurable
  let F (i : ℕ) (z : T) := (f z,readLetterOn p (f z) i)
  have hF (i : ℕ) : Measurable (F i) :=
    cf.measurable.prodMk (readLetterOn_measurable measurable_const cf.measurable i)
  have he : rosterWitnesses H r p=⋃ i : ℕ,F i '' U := Set.ext fun z=>by
    constructor
    · rintro ⟨hx,hp,i,hi⟩
      obtain ⟨t,ht⟩ := hf.symm ▸ hx
      refine mem_iUnion.mpr ⟨i,t,?_,?_⟩
      · change isPrefixRoster p (f t)
        simpa only [ht] using hp
      · refine Prod.ext ht ?_
        change readLetterOn p (f t) i=z.2
        rw [ht,←hi]
    · intro hz
      obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hz
      exact ⟨hf ▸ mem_range_self t,ht,i,rfl⟩
  rw [he]
  exact AnalyticSet.iUnion (fun i=>hU.analyticSet_image (hF i))

def FixedPrefixChain (H : Set (RawPlacementPresentation b)) (r : Rank b) : Prop :=
  ∀ x∈H,∀ y∈H,
    (∀ q : Before r, PlacementRosterLe x y q.1 ∧ PlacementRosterLe y x q.1) →
    PlacementRosterLe x y r ∨ PlacementRosterLe y x r

omit [Countable (Rank b)] in
theorem fixedPrefixChain_of_comparable (H : Set (RawPlacementPresentation b)) (r : Rank b)
    (h : ∀ x∈H,∀ y∈H,PlacementFirstDifference x y r→PlacementRosterLe x y r ∨ PlacementRosterLe y x r) :
    FixedPrefixChain H r := by
  intro x hx y hy hp
  by_cases he : PlacementRosterLe x y r ∧ PlacementRosterLe y x r
  · exact Or.inl he.1
  · exact h x hx y hy ⟨fun q hq=>hp ⟨q,hq⟩,he⟩

theorem omittedLetters_countable_of_chain (hH : AnalyticSet H) (hCh : FixedPrefixChain H r)
    (p : ShortRaw r) : {u | (p,u)∈possibleOmittedLetter H r}.Countable := by
  let : PolishSpace (RawPlacementPresentation b) := PolishSpace.mk
  let : BorelSpace (RawPlacementPresentation b) := inferInstance
  have hZ : (Prod.snd '' rosterWitnesses H r p).Countable :=
    ErasureReflection.analytic_chain_countable_union (rosterWitnesses_analytic hH p)
      (fun x y=>PlacementRosterLe x y r) (rosterLe_measurable measurable_fst measurable_snd r)
      (fun x=>(Set.countable_range (readLetterOn p x)).mono (fun u hu=>by
        obtain ⟨i,hi⟩ := hu.2.2
        exact ⟨i,hi.symm⟩))
      (fun u hu v hv=>hCh u.1 hu.1 v.1 hv.1 (sharedPrefix_from_hasPrefix hu.2.1 hv.2.1))
      (fun u hu v hv h=>by
        obtain ⟨i,hi⟩ := hu.2.2
        obtain ⟨j,hj⟩ := h i
        exact ⟨hv.1,hv.2.1,j,hi.trans (readLetterOn_eq_of_letterEq p _ _ _ _ hj)⟩)
  exact hZ.mono (fun u hu=>by
    obtain ⟨x,hx,hp,i,hi⟩ := hu
    exact ⟨(x,u),⟨hx,hp,i,hi⟩,rfl⟩)

theorem omittedReader_of_chain (hH : AnalyticSet H) (hCh : FixedPrefixChain H r) :
    Nonempty (ErasureReader H r) := by
  let : PolishSpace (ShortRaw r) := PolishSpace.mk
  let : BorelSpace (ShortRaw r) := inferInstance
  let : PolishSpace (RawLetter r) := PolishSpace.mk
  let : BorelSpace (RawLetter r) := inferInstance
  obtain ⟨B,hB,hsub,hCount⟩ := ErasureReflection.analytic_countable_sections_borel_envelope
    (possibleOmittedLetter_analytic hH r) (omittedLetters_countable_of_chain hH hCh)
  let blank : RawLetter r := fun _=>false
  let B' : Set (ShortRaw r×RawLetter r) := B ∪ Prod.snd ⁻¹' {blank}
  have hB' : MeasurableSet B' := hB.union ((measurableSet_singleton blank).preimage measurable_snd)
  have hCount' (p : ShortRaw r) : {u | (p,u)∈B'}.Countable :=
    show ({u | (p,u)∈B} ∪ {blank}).Countable from (hCount p).union (countable_singleton _)
  obtain ⟨e,he,cover⟩ := LusinNovikov.exists_total_borel_enumerator hB' hCount'
    (fun p=>⟨blank,show (p,blank)∈B' from Or.inr rfl⟩)
  exact ⟨⟨e,he,fun p u h=>(cover p u).mp (Or.inl (hsub h))⟩⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.omittedReader_of_chain
