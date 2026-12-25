import IU911Pieces
import IUBorelCategoryStock

/-! Borel graphs and coverage on each orbit where the original field is constant. -/

namespace InvariantsUniversality.OrbitCompact

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Classical Topology

universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G]
  {Z : Type v} [MulAction G Z] {Y : Type w}

theorem mem_piece_iff (D : Set (Z × Y)) (U : Set G) (z : Z) (y : Y) :
    y ∈ piece D U z ↔ IsMeagre ({g : G | (g • z, y) ∉ D} ∩ U) := by
  change (∀ᶠ g in residual G, g ∈ U → (g • z, y) ∈ D) ↔
    (∀ᶠ g in residual G, ¬((g • z, y) ∉ D ∧ g ∈ U))
  apply eventually_congr
  exact Eventually.of_forall fun _ => by tauto

variable [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace Z] [MeasurableSpace Y]

/-- The change of variables into the graph uses only joint Borel measurability. -/
theorem piece_graph_borel [StandardBorelSpace Z] [TopologicalSpace Y] [PolishSpace Y]
    [BorelSpace Y] (act : Measurable (fun p : G × Z => p.1 • p.2))
    {D : Set (Z × Y)} (mD : MeasurableSet D) {U : Set G} (oU : IsOpen U) :
    MeasurableSet {p : Z × Y | p.2 ∈ piece D U p.1} := by
  let := upgradeStandardBorel Z
  let bad : Set ((Z × Y) × G) := {p | (p.2 • p.1.1, p.1.2) ∉ D}
  have mb : MeasurableSet bad :=
    mD.compl.preimage ((act.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst))
  have eq : {p : Z × Y | p.2 ∈ piece D U p.1} = (BorelCategory.largeParameters bad U)ᶜ := by
    ext p
    change p.2 ∈ piece D U p.1 ↔ ¬¬ IsMeagre (BorelCategory.Section bad p ∩ U)
    rw [not_not]
    exact mem_piece_iff D U p.1 p.2
  rw [eq]
  exact (BorelCategory.measurableSet_largeParameters mb oU).compl

/-- A countable Borel cover of G has a member comeager in a nonempty basic open. -/
theorem capture_in_basis {B : Set (Set G)} (basis : IsTopologicalBasis B) (h0 : ∅ ∉ B)
    {A : ℕ → Set G} (mA : ∀ n, MeasurableSet (A n)) (cov : ∀ g, ∃ n, g ∈ A n) :
    ∃ n, ∃ U : B, IsMeagre ((A n)ᶜ ∩ U.val) := by
  have ex : ∃ n, ¬IsMeagre (A n) := by
    by_contra! h
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
      ((isMeagre_iUnion h).mono fun g _ => mem_iUnion.mpr (cov g))
  obtain ⟨n, hn⟩ := ex
  have h : ¬IsMeagre ((A n)ᶜᶜ ∩ (univ : Set G)) := by simpa using hn
  obtain ⟨U, _, hu⟩ :=
    (BorelCategory.complement_test basis h0 (mA n).compl.baireMeasurableSet isOpen_univ).mp h
  exact ⟨n, U, hu⟩

omit [Group G] [TopologicalSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem basis_nonempty {B : Set (Set G)} (h0 : ∅ ∉ B) (U : B) : U.val.Nonempty :=
  nonempty_iff_ne_empty.mpr fun h => h0 (h ▸ U.property)

/-- Only the orbit of z has to be invariant. -/
theorem piece_cover (act : Measurable (fun p : G × Z => p.1 • p.2))
    {B : Set (Set G)} (basis : IsTopologicalBasis B) (h0 : ∅ ∉ B)
    {D : ℕ → Set (Z × Y)} (mD : ∀ n, MeasurableSet (D n))
    {P : Set (Z × Y)} (cov : (⋃ n, D n) = P) (z : Z)
    (inv : ∀ g : G, Prod.mk (g • z) ⁻¹' P = Prod.mk z ⁻¹' P) :
    (⋃ i : ℕ × B, piece (D i.1) i.2.val z) = Prod.mk z ⁻¹' P := by
  ext y
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨n, U⟩, hy⟩
    have hr : ∀ᶠ g in residual G, g ∈ U.val → (g • z, y) ∈ D n := hy
    obtain ⟨g, hg, hu⟩ := (dense_of_mem_residual hr).exists_mem_open
      (basis.isOpen U.property) (basis_nonempty h0 U)
    rw [← inv g]
    change (g • z, y) ∈ P
    rw [← cov]
    exact mem_iUnion.mpr ⟨n, hg hu⟩
  · intro hy
    let A (n : ℕ) : Set G := {g | (g • z, y) ∈ D n}
    have mA (n : ℕ) : MeasurableSet (A n) :=
      (mD n).preimage ((act.comp (measurable_id.prodMk measurable_const)).prodMk measurable_const)
    have all (g : G) : ∃ n, g ∈ A n := by
      have hg : y ∈ Prod.mk (g • z) ⁻¹' P := by rwa [inv g]
      change (g • z, y) ∈ P at hg
      rw [← cov] at hg
      obtain ⟨n, hn⟩ := mem_iUnion.mp hg
      exact ⟨n, hn⟩
    obtain ⟨n, U, hm⟩ := capture_in_basis basis h0 mA all
    exact ⟨(n, U), (mem_piece_iff (D n) U.val z y).mpr hm⟩

end InvariantsUniversality.OrbitCompact
