import IUPrintedErasurePrefixReadsStock
import Mathlib.MeasureTheory.Constructions.Polish.Basic

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory Topology TopologicalSpace
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {b : Ordinal.{u}} {r : Rank b}

def possibleOmittedLetter (H : Set (RawPlacementPresentation b)) (r : Rank b) :
    Set (ShortRaw r × RawLetter r) :=
  {z | ∃ x∈H, isPrefixRoster z.1 x ∧ ∃ i, z.2 = readLetterOn z.1 x i}

theorem possibleOmittedLetter_countable
    (H : Set (RawPlacementPresentation b)) (r : Rank b)
    (hNo : ∀ x∈H,∀ y∈H,¬PlacementFirstDifference x y r)
    (p : ShortRaw r) : {u | (p,u)∈possibleOmittedLetter H r}.Countable := by
  by_cases e : ∃ x∈H,isPrefixRoster p x
  · obtain ⟨x,hx,hp⟩ := e
    apply (Set.countable_range (readLetterOn p x)).mono
    rintro u ⟨y,hy,hpy,j,hu⟩
    change u=readLetterOn p y j at hu
    rw [hu]
    have h : PlacementRosterLe y x r ∧ PlacementRosterLe x y r := by
      by_contra h
      exact (hNo y hy x hx) ⟨fun q hq=>sharedPrefix_from_hasPrefix hpy hp ⟨q,hq⟩,h⟩
    obtain ⟨i,hi⟩ := h.1 j
    exact ⟨i,(readLetterOn_eq_of_letterEq p y x j i hi).symm⟩
  · apply Set.countable_empty.mono
    rintro u ⟨x,hx,hpx,_⟩
    exact (e ⟨x,hx,hpx⟩).elim

variable [Countable (Rank b)]

theorem possibleOmittedLetter_analytic
    {H : Set (RawPlacementPresentation b)} (hH : AnalyticSet H) (r : Rank b) :
    AnalyticSet (possibleOmittedLetter H r) := by
  obtain ⟨T,tT,pT,f,cf,hf⟩ := analyticSet_iff_exists_polishSpace_range.mp hH
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  let U : Set (ShortRaw r × T) := {z | isPrefixRoster z.1 (f z.2)}
  have hU : MeasurableSet U := isPrefixRoster_measurable measurable_fst (cf.measurable.comp measurable_snd)
  let F (i : ℕ) (z : ShortRaw r × T) : ShortRaw r × RawLetter r :=
    (z.1,readLetterOn z.1 (f z.2) i)
  have hF (i : ℕ) : Measurable (F i) := measurable_fst.prodMk
    (readLetterOn_measurable measurable_fst (cf.measurable.comp measurable_snd) i)
  have eq : possibleOmittedLetter H r = ⋃ i : ℕ,F i '' U := Set.ext fun z=>by
    constructor
    · rintro ⟨x,hx,hp,i,hi⟩
      obtain ⟨t,rfl⟩ := hf.symm ▸ hx
      refine mem_iUnion.mpr ⟨i,(z.1,t),hp,?_⟩
      exact Prod.ext rfl hi.symm
    · intro hz
      obtain ⟨i,⟨p,t⟩,hp,rfl⟩ := mem_iUnion.mp hz
      exact ⟨f t,hf ▸ mem_range_self t,hp,i,rfl⟩
  rw [eq]
  let : BorelSpace (ShortRaw r) := inferInstance
  let : BorelSpace (RawLetter r) := inferInstance
  let : SecondCountableTopology (ShortRaw r) := inferInstance
  let : SecondCountableTopology (RawLetter r) := inferInstance
  exact AnalyticSet.iUnion (fun i=>hU.analyticSet_image (hF i))

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.possibleOmittedLetter_analytic
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.possibleOmittedLetter_countable
