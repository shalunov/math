import RightCosets
import IU911Category
import IU911Hits

/-! Theorem 9.1.1, first orbit argument (InvariantChoice.tex, lines 1958–1980). -/

namespace InvariantsUniversality.OrbitCompact

open Set Function TopologicalSpace MeasureTheory CountableNovikov
open scoped Classical

universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G]
  {Z : Type v} [MulAction G Z] {Y : Type w}

/-- An enumeration of precisely the category pieces. -/
def family (D : ℕ → Set (Z × Y)) {B : Set (Set G)} (e : ℕ → ℕ × B) (j : ℕ) (z : Z) : Set Y :=
  piece (D (e j).1) (e j).2.val z

/-- Right translation permutes the basic sets. A surjective enumeration may
repeat a piece, so the asserted equality concerns ranges. -/
theorem family_range [IsTopologicalGroup G] (D : ℕ → Set (Z × Y)) {B : Set (Set G)}
    (tr : ∀ U ∈ B, ∀ h : G, (fun g => g * h) '' U ∈ B)
    {e : ℕ → ℕ × B} (onto : Surjective e) (h : G) (z : Z) :
    range (fun j => family D e j (h • z)) = range (fun j => family D e j z) := by
  have sub (a : G) (x : Z) :
      range (fun j => family D e j (a • x)) ⊆ range (fun j => family D e j x) := by
    rintro _ ⟨j, rfl⟩
    let V : B := ⟨(fun g => g * a) '' (e j).2.val, tr _ (e j).2.property a⟩
    obtain ⟨k, hk⟩ := onto ((e j).1, V)
    refine ⟨k, ?_⟩
    dsimp only [family]
    rw [hk, piece_translate]
  apply Subset.antisymm (sub h z)
  simpa only [inv_smul_smul] using sub h⁻¹ (h • z)

variable [PolishSpace G] [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace Z] [StandardBorelSpace Z]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The witnesses are the ordinary compact graphs and a right-coset basis.
The one enumeration works simultaneously on every orbit where P is invariant.
Neither the individual ordinary graphs nor the enumerated pieces need be invariant. -/
theorem orbit_compact_decomposition_local (act : Measurable (fun p : G × Z => p.1 • p.2))
    {P : Set (Z × Y)} (mP : MeasurableSet P)
    (sP : ∀ z, IsSigmaCompact (Prod.mk z ⁻¹' P)) :
    ∃ (D : ℕ → Set (Z × Y)) (B : Set (Set G)) (e : ℕ → ℕ × B),
      (∀ n, MeasurableSet (D n)) ∧ (∀ n z, IsCompact (Prod.mk z ⁻¹' D n)) ∧ (⋃ n, D n) = P ∧
      B.Countable ∧ ∅ ∉ B ∧ IsTopologicalBasis B ∧
      (∀ U ∈ B, ∀ h : G, (fun g => g * h) '' U ∈ B) ∧
      (∀ U ∈ B, ∃ H : OpenSubgroup G, ∃ a : G, U = (fun x => x * a) '' (H : Set G)) ∧
      Surjective e ∧
      (∀ j, MeasurableSet {p : Z × Y | p.2 ∈ family D e j p.1}) ∧
      (∀ j z, IsCompact (family D e j z)) ∧
      (∀ j (V : Set Y), IsOpen V → MeasurableSet {z | (family D e j z ∩ V).Nonempty}) ∧
      (∀ z, (∀ g : G, Prod.mk (g • z) ⁻¹' P = Prod.mk z ⁻¹' P) →
        (⋃ j, family D e j z) = Prod.mk z ⁻¹' P) ∧
      (∀ (h : G) z, range (fun j => family D e j (h • z)) = range (fun j => family D e j z)) := by
  obtain ⟨D, mD, cD, cov⟩ := ordinary_borel_compact_decomposition mP sP
  obtain ⟨B, ct, h0, basis, tr, cosets⟩ := exists_right_basis G
  obtain ⟨U, hu, _, _⟩ := basis.exists_subset_of_mem_open (mem_univ (1 : G)) isOpen_univ
  let : Nonempty B := ⟨⟨U, hu⟩⟩
  let : Countable B := ct.to_subtype
  obtain ⟨e, onto⟩ := exists_surjective_nat (ℕ × B)
  have mg (j : ℕ) : MeasurableSet {p : Z × Y | p.2 ∈ family D e j p.1} :=
    piece_graph_borel act (mD (e j).1) (basis.isOpen (e j).2.property)
  have comp (j : ℕ) (z : Z) : IsCompact (family D e j z) :=
    piece_compact (cD (e j).1) (basis.isOpen (e j).2.property) (basis_nonempty h0 (e j).2) z
  refine ⟨D, B, e, mD, cD, cov, ct, h0, basis, tr, cosets, onto, mg, comp,
    fun j _ hV => hit_open (mg j) (comp j) hV, ?_, family_range D tr onto⟩
  intro z inv
  exact (onto.iUnion_comp (fun i => piece (D i.1) i.2.val z)).trans
    (piece_cover act basis h0 mD cov z inv)

/-- For a globally invariant Borel field, obtain actual Borel maps into the
Vietoris hyperspace of compact sets, with exact union and invariant range. -/
theorem orbit_compact_decomposition (act : Measurable (fun p : G × Z => p.1 • p.2))
    {P : Set (Z × Y)} (mP : MeasurableSet P)
    (sP : ∀ z, IsSigmaCompact (Prod.mk z ⁻¹' P))
    (inv : ∀ z, ∀ g : G, Prod.mk (g • z) ⁻¹' P = Prod.mk z ⁻¹' P) :
    ∃ C : ℕ → Z → Compacts Y,
      (∀ j, @Measurable Z (Compacts Y) _ (borel _) (C j)) ∧
      (∀ j, MeasurableSet {p : Z × Y | p.2 ∈ C j p.1}) ∧
      (∀ j (V : Set Y), IsOpen V → MeasurableSet {z | ((C j z : Set Y) ∩ V).Nonempty}) ∧
      (∀ z, (⋃ j, (C j z : Set Y)) = Prod.mk z ⁻¹' P) ∧
      (∀ (h : G) z, range (fun j => C j (h • z)) = range (fun j => C j z)) := by
  obtain ⟨D, B, e, _, _, _, _, _, _, _, _, _, mg, comp, hits, cov, hr⟩ :=
    orbit_compact_decomposition_local act mP sP
  let C (j : ℕ) (z : Z) : Compacts Y := ⟨family D e j z, comp j z⟩
  refine ⟨C, fun j => vietoris_measurable (mg j) (comp j), mg, hits, fun z => cov z (inv z), ?_⟩
  intro h z
  apply (Set.image_injective.mpr (show Injective ((↑) : Compacts Y → Set Y) from
    SetLike.coe_injective))
  rw [← range_comp, ← range_comp]
  exact hr h z

end InvariantsUniversality.OrbitCompact
