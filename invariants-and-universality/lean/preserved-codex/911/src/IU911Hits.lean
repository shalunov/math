import IU911Pieces
import IUOrdinaryBorelCompactDecomposition
import Mathlib.Topology.Sets.VietorisTopology

/-! Borel hit tests and measurability into the Vietoris space including the empty compact. -/

namespace InvariantsUniversality.OrbitCompact

open Set TopologicalSpace MeasureTheory CountableNovikov
open scoped Classical

universe v w
variable {Z : Type v} [MeasurableSpace Z] [StandardBorelSpace Z]
  {Y : Type w} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Project a Borel relation with genuine sigma-compact sections by ordinary
compact decomposition and Borel projection of each compact-section graph. -/
theorem sigmaCompact_projection {P : Set (Z × Y)} (mP : MeasurableSet P)
    (sP : ∀ z, IsSigmaCompact (Prod.mk z ⁻¹' P)) : MeasurableSet (Prod.fst '' P) := by
  obtain ⟨D, mD, cD, cov⟩ := ordinary_borel_compact_decomposition mP sP
  let := upgradeStandardBorel Z
  rw [← cov, image_iUnion]
  exact MeasurableSet.iUnion fun n => compact_graph_projection_borel (mD n) (cD n)

variable {C : Z → Set Y}

/-- Identify hits with the projection of the restricted graph. -/
theorem hit_of_sigmaCompact (mC : MeasurableSet {p : Z × Y | p.2 ∈ C p.1})
    {V : Set Y} (mV : MeasurableSet V) (s : ∀ z, IsSigmaCompact (C z ∩ V)) :
    MeasurableSet {z | (C z ∩ V).Nonempty} := by
  let Q : Set (Z × Y) := {p | p.2 ∈ C p.1} ∩ Prod.snd ⁻¹' V
  have mQ : MeasurableSet Q := mC.inter (mV.preimage measurable_snd)
  have eq : {z | (C z ∩ V).Nonempty} = Prod.fst '' Q := by
    ext z
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(z, y), hy, rfl⟩
    · rintro ⟨⟨x, y⟩, hy, rfl⟩
      exact ⟨y, hy⟩
  rw [eq]
  exact sigmaCompact_projection mQ s

theorem hit_open (mC : MeasurableSet {p : Z × Y | p.2 ∈ C p.1})
    (cC : ∀ z, IsCompact (C z)) {V : Set Y} (oV : IsOpen V) :
    MeasurableSet {z | (C z ∩ V).Nonempty} :=
  hit_of_sigmaCompact mC oV.measurableSet fun z => compact_inter_open_sigmaCompact (cC z) oV

/-- Both halves of a finite Vietoris basic open are Borel. The upper test
is a missed closed set, whose intersection with each compact is compact. -/
theorem vietoris_measurable (mC : MeasurableSet {p : Z × Y | p.2 ∈ C p.1})
    (cC : ∀ z, IsCompact (C z)) :
    @Measurable Z (Compacts Y) _ (borel _) (fun z => ⟨C z, cC z⟩) := by
  rw [Compacts.isTopologicalBasis.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨u, ⟨fin, hopen⟩, rfl⟩
  have ou : IsOpen (⋃₀ u) := isOpen_sUnion hopen
  have miss : MeasurableSet {z | C z ⊆ ⋃₀ u} := by
    have h := hit_of_sigmaCompact mC ou.isClosed_compl.measurableSet
      (fun z => ((cC z).inter_right ou.isClosed_compl).isSigmaCompact)
    simpa only [Set.compl_ofPred, inter_compl_nonempty_iff, not_not] using h.compl
  change MeasurableSet {z | C z ⊆ ⋃₀ u ∧ ∀ U ∈ u, (C z ∩ U).Nonempty}
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact miss.inter (MeasurableSet.biInter fin.countable fun U hU => hit_open mC cC (hopen U hU))

end InvariantsUniversality.OrbitCompact
