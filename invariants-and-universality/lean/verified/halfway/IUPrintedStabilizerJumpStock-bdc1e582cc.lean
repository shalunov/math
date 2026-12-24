import IUCategoryNamedStabilizerQuotientStock
import IUPrintedGenericRosterPolishActionStock

namespace InvariantsUniversality.Chapter4.MeagerSpectrum
open Set Filter Topology MeasureTheory Function Ordinal
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Chapter4.CategoryAlgebra
open InvariantsUniversality.Chapter4.CategoryNames
open InvariantsUniversality.PolishPermutation
open scoped Classical Topology
noncomputable section
universe u v

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group

variable {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
variable (hc : Countable (Iio a))
include hc

private theorem genericTower_nonempty_for_stabilizer : Nonempty (GenericTower M) := by
  let _ : Countable (Rank a) := hc
  let _ : Nonempty (ActualDiagram M) := ⟨diagramDefault _⟩
  exact (printedGenericDiagrams_dense (printedDiagramSpec M.schedule)).nonempty.to_subtype

theorem genericComparator_equivalence : Equivalence (GenericComparator M) := by
  let h := prefixEquivalence M.L hc (printedDiagramSpec M.schedule) a
  exact ⟨fun x=>h.refl x.val,fun hh=>h.symm hh,fun hh hi=>h.trans hh hi⟩

theorem genericComparator_measurable : MeasurableSet {p : GenericTower M×GenericTower M |
    GenericComparator M p.1 p.2} := by
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  exact (prefixBorel M.L hc (printedDiagramSpec M.schedule) a).preimage
    ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd))

theorem fs_reduces_iff_generic_comeager {Y : Type*} [MeasurableSpace Y]
    (ha : 0<a) (R : Chapter1.Relation Y) :
    Chapter1.Reduces (FS M.L a).rel R ↔
    (∃ V : Set (GenericTower M), MeasurableSet V ∧ V∈residual (GenericTower M) ∧
      ∃ f : V→Y,Measurable f ∧ ∀ x y : V,GenericComparator M x.val y.val↔R (f x) (f y)) := by
  let _ : PolishSpace (GenericTower M) := genericTower_polish_original M hc
  let _ : BorelSpace (GenericTower M) := genericTower_measurableBorel M hc
  let _ : Nonempty (GenericTower M) := genericTower_nonempty_for_stabilizer M hc
  obtain ⟨_,self,fromFS,toFS⟩ := printed_positive_presentation_4_4_1 M hc ha
  constructor
  · intro h
    obtain ⟨f,mf,hf⟩ := toFS.trans h
    exact ⟨univ,MeasurableSet.univ,Filter.univ_mem, f ∘ Subtype.val,
      mf.comp measurable_subtype_coe,fun x y=>hf x.val y.val⟩
  · rintro ⟨V,mV,rV,f,mf,hf⟩
    have hV : ¬IsMeagre V := by
      intro hn
      obtain ⟨x,hx⟩ := (dense_of_mem_residual (inter_mem rV hn)).nonempty
      exact hx.2 hx.1
    obtain ⟨g,cg,_,hg,eg⟩ := self V hV mV.baireMeasurableSet
    let gV (x : GenericTower M) : V := ⟨g x,hg (mem_range_self x)⟩
    have mg : Measurable gV := cg.measurable.subtype_mk
    exact fromFS.trans ⟨f ∘ gV,mf.comp mg,fun x y=>(eg x y).trans (hf (gV x) (gV y))⟩

/-- The printed L_a inside the one Cohen algebra, at any chosen
identification of its concrete presentation. -/
def genericJumpCohenStabilizer
    {j : GenericTower M→ℕ→Bool} (hj : MeasurableEmbedding j)
    (J : RegularOpen (GenericTower M×(ℕ→Bool))≃o RegularOpen (ℕ→Bool)) :
    Subgroup CommonCohenGroup :=
  let _ : PolishSpace (GenericTower M) := genericTower_polish_original M hc
  let _ : BorelSpace (GenericTower M) := genericTower_measurableBorel M hc
  let _ : Nonempty (GenericTower M) := genericTower_nonempty_for_stabilizer M hc
  MulAction.stabilizer CommonCohenGroup
    (fixedCohenFirstPoint hj (genericComparator_equivalence M hc) J)

/-- Literal second assertion for the single K, the actual L_a, arbitrary
target and identification, and actual quotient of Cohen names. -/
theorem printed_stabilizer_jump_4_4_3
    (ha : 0<a) {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {j : GenericTower M→ℕ→Bool} (hj : MeasurableEmbedding j)
    (J : RegularOpen (GenericTower M×(ℕ→Bool))≃o RegularOpen (ℕ→Bool))
    {i : Y→ℕ→Bool} (hi : MeasurableEmbedding i)
    {R : Chapter1.Relation Y} (eR : Equivalence R)
    (hR : AnalyticSet {p : Y×Y | R p.1 p.2}) :
    Chapter1.Reduces (FS M.L a).rel R ↔
      ∃ f : (CommonCohenGroup ⧸ genericJumpCohenStabilizer M hc hj J) ↪
        NamedPointClasses (X:=ℕ→Bool) hi eR,
        ∀ (g : CommonCohenGroup) x,f (g • x)=g • f x := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (GenericTower M) := genericTower_polish_original M hc
  let _ : BorelSpace (GenericTower M) := genericTower_measurableBorel M hc
  let _ : Nonempty (GenericTower M) := genericTower_nonempty_for_stabilizer M hc
  let _ : PolishSpace (GenericRosterGroup M) := genericRosterGroup_polish M
  let _ : MulAction (GenericRosterGroup M) (GenericTower M) := genericRosterAction M
  let _ : ContinuousSMul (GenericRosterGroup M) (GenericTower M) :=
    ⟨genericRosterMove_continuous M⟩
  rw [fs_reduces_iff_generic_comeager M hc ha R,cosetEquivariantEmbedding_iff_stabilizer]
  exact fixedCohen_comeager_reduces_iff hj hi (genericComparator_equivalence M hc)
    (genericComparator_measurable M hc) (genericComparator_iff_actual_roster_orbit M hc) eR hR J

/-- The required codes and common algebra identification always exist;
they are not extra restrictions. This chooses the source choices once,
before any analytic target. -/
theorem printed_stabilizer_jump_uniform_source_4_4_3 (ha : 0<a) :
    ∃ (j : GenericTower M→ℕ→Bool) (hj : MeasurableEmbedding j)
      (J : RegularOpen (GenericTower M×(ℕ→Bool))≃o RegularOpen (ℕ→Bool)),
      ∀ (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        [Nonempty Y] {R : Chapter1.Relation Y} (eR : Equivalence R),
        (AnalyticSet {p : Y×Y | R p.1 p.2}) →
        ∃ (i : Y→ℕ→Bool) (hi : MeasurableEmbedding i),
          Chapter1.Reduces (FS M.L a).rel R ↔
            ∃ f : (CommonCohenGroup ⧸ genericJumpCohenStabilizer M hc hj J) ↪
              NamedPointClasses (X:=ℕ→Bool) hi eR,
              ∀ (g : CommonCohenGroup) x,f (g • x)=g • f x := by
  let _ : PolishSpace (GenericTower M) := genericTower_polish_original M hc
  let _ : BorelSpace (GenericTower M) := genericTower_measurableBorel M hc
  let _ : Nonempty (GenericTower M) := genericTower_nonempty_for_stabilizer M hc
  obtain ⟨j,hj⟩ := exists_nicePoint_code (GenericTower M)
  obtain ⟨J⟩ := commonCohenAlgebra (GenericTower M)
  refine ⟨j,hj,J,?_⟩
  intro Y _ _ _ _ _ R eR hR
  obtain ⟨i,hi⟩ := exists_nicePoint_code Y
  exact ⟨i,hi,printed_stabilizer_jump_4_4_3 M hc ha hj J hi eR hR⟩

omit hc in
/-- The rank is arbitrary positive countable; the concrete schedule and
interval model are the stock constructed ones, not extra hypotheses. -/
theorem printed_stabilizer_jump_for_countable_rank_4_4_3 (a : Ordinal.{u})
    (hc : Countable (Iio a)) (ha : 0<a) :
    let M := instantiatedPrintedIntervalTheorem a hc
    ∃ (j : GenericTower M→ℕ→Bool) (hj : MeasurableEmbedding j)
      (J : RegularOpen (GenericTower M×(ℕ→Bool))≃o RegularOpen (ℕ→Bool)),
      ∀ (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        [Nonempty Y] {R : Chapter1.Relation Y} (eR : Equivalence R),
        (AnalyticSet {p : Y×Y | R p.1 p.2}) →
        ∃ (i : Y→ℕ→Bool) (hi : MeasurableEmbedding i),
          Chapter1.Reduces (FS M.L a).rel R ↔
            ∃ f : (CommonCohenGroup ⧸ genericJumpCohenStabilizer M hc hj J) ↪
              NamedPointClasses (X:=ℕ→Bool) hi eR,
              ∀ (g : CommonCohenGroup) x,f (g • x)=g • f x :=
  printed_stabilizer_jump_uniform_source_4_4_3 (instantiatedPrintedIntervalTheorem a hc) hc ha

#print axioms printed_stabilizer_jump_for_countable_rank_4_4_3

#print axioms fs_reduces_iff_generic_comeager
#print axioms printed_stabilizer_jump_4_4_3
#print axioms printed_stabilizer_jump_uniform_source_4_4_3
end
end InvariantsUniversality.Chapter4.MeagerSpectrum
