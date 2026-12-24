import IUPrintedPairedMatchingTopologyStock
import IUChapter4ClosedMeagerSpectrumStock

universe u

namespace InvariantsUniversality.Chapter4.MeagerSpectrum
open Set Filter Topology MeasureTheory Function Ordinal
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.SmoothDiagramAction
open InvariantsUniversality.PolishPermutation
open scoped Classical Topology
noncomputable section

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish

variable {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)

abbrev GenericRosterGroup := parentSubgroup (printedDiagramSpec M.schedule)

theorem genericRosterGroup_polish [Countable (Rank a)] : PolishSpace (GenericRosterGroup M) :=
  parentSubgroup_polish _

def genericRosterMove (g : GenericRosterGroup M) (x : GenericTower M) : GenericTower M :=
  ⟨(subgroupReindexing M.schedule g).map x.val,
    (subgroupReindexing M.schedule g).preserves_printedGenericDiagrams _ x.property⟩

@[instance_reducible] def genericRosterAction : MulAction (GenericRosterGroup M) (GenericTower M) where
  smul := genericRosterMove M
  one_smul x := by
    apply Subtype.ext
    have e : subgroupReindexing M.schedule (1 : GenericRosterGroup M) =
        printedIdReindexing (printedDiagramSpec M.schedule) :=
      RawReindexing.eq_of_equal_perms _ _ (by funext r;ext i;rfl)
    change (subgroupReindexing M.schedule (1 : GenericRosterGroup M)).map x.val=x.val
    rw [e]
    exact printedIdReindexing_map (printedDiagramSpec M.schedule) x.val
  mul_smul g h x := by
    apply Subtype.ext
    have e : subgroupReindexing M.schedule (g*h) =
        (subgroupReindexing M.schedule h).after (subgroupReindexing M.schedule g) :=
      RawReindexing.eq_of_equal_perms _ _ (by funext r;ext i;rfl)
    change (subgroupReindexing M.schedule (g*h)).map x.val =
      (subgroupReindexing M.schedule g).map ((subgroupReindexing M.schedule h).map x.val)
    rw [e,RawReindexing.after_map]

theorem genericRosterMove_continuous :
    Continuous (fun p : GenericRosterGroup M × GenericTower M => genericRosterMove M p.1 p.2) := by
  apply Continuous.subtype_mk
  apply RawReindexing.variable_map_continuous
  · intro r i
    exact (continuous_perm_apply i).comp
      ((continuous_apply r).comp (continuous_subtype_val.comp continuous_fst))
  · intro r i
    exact (continuous_perm_symm_apply i).comp
      ((continuous_apply r).comp (continuous_subtype_val.comp continuous_fst))
  · exact continuous_subtype_val.comp continuous_snd

/-- Orbits of the entire Polish parent-preserving group are exactly
the full prefix equivalence on the original injective presentations. -/
theorem genericComparator_iff_actual_roster_orbit (hc : Countable (Iio a)) (x y : GenericTower M) :
    GenericComparator M x y ↔ ∃ g : GenericRosterGroup M,genericRosterMove M g x=y := by
  constructor
  · intro h
    let D := printedDiagramSpec M.schedule
    let F := injectivePrefixMatching M.L hc D a x.val y.val
      (printedGenericDiagrams_injective D a x.property)
      (printedGenericDiagrams_injective D a y.property) h
    let E := printedPrefixReindexing F
    let g : GenericRosterGroup M := ⟨E.perm,E.parent⟩
    have hg : subgroupReindexing M.schedule g=E :=
      RawReindexing.eq_of_equal_perms _ _ (by funext r;ext i;rfl)
    refine ⟨g,Subtype.ext ?_⟩
    change (subgroupReindexing M.schedule g).map x.val=y.val
    rw [hg]
    funext r
    exact E.agreesOnPrefix F (printedPrefixReindexing_extends F) r r.property
  · rintro ⟨g,hg⟩
    change Prefix (printedDiagramSpec M.schedule) a x.val y.val
    rw [←hg]
    exact (subgroupReindexing M.schedule g).prefixRelated x.val a

#print axioms genericRosterGroup_polish
#print axioms genericRosterAction
#print axioms genericRosterMove_continuous
#print axioms genericComparator_iff_actual_roster_orbit
end
end InvariantsUniversality.Chapter4.MeagerSpectrum
