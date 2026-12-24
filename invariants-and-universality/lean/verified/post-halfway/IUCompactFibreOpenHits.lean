import IUCompactFibreClopenHits
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

open Set Function Filter MeasureTheory MeasurableSpace Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension PrimeChain

universe u v

theorem compact_graph_cantor_open_hit_borel {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {P : Set (X×Cantor)} (mP : MeasurableSet P)
    (comp : ∀ x,IsCompact (fibreSection P x)) {V : Set Cantor} (oV : IsOpen V) :
    MeasurableSet {x | (fibreSection P x ∩ V).Nonempty} := by
  let T (t : CubeCellName) : Set X := if cubeCell t⊆V
    then {x | (fibreSection P x∩cubeCell t).Nonempty} else ∅
  have mT (t : CubeCellName) : MeasurableSet (T t) := by
    unfold T
    split_ifs
    · exact compact_graph_clopen_hit_borel mP comp t
    · exact MeasurableSet.empty
  have eq : {x | (fibreSection P x∩V).Nonempty} = ⋃ t,T t := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨y,hy,hV⟩
      obtain ⟨_,⟨z,n,rfl⟩,hz,sub⟩ :=
        (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ=>Bool)).exists_subset_of_mem_open hV oV
      let t : CubeCellName := ⟨n,wordRead n z⟩
      have inc : cubeCell t⊆V := by
        simpa only [t,cubeCell_equals_cylinder] using sub
      refine ⟨t,?_⟩
      have eq : T t = {x | (fibreSection P x∩cubeCell t).Nonempty} := ite_eq_left inc
      rw [eq]
      exact ⟨y,hy,by simpa only [t,cubeCell_equals_cylinder] using hz⟩
    · rintro ⟨t,ht⟩
      by_cases q : cubeCell t⊆V
      · have eq : T t = {x | (fibreSection P x∩cubeCell t).Nonempty} := ite_eq_left q
        rw [eq] at ht
        obtain ⟨y,hy,hy'⟩ := ht
        exact ⟨y,hy,q hy'⟩
      · simp [T,q] at ht
  rw [eq]
  exact MeasurableSet.iUnion mT

/-- An actual Borel graph with compact sections has Borel open hit
tests. This variant permits noncompact Polish target spaces, without
postulating an Effros presentation or a chosen compact exhaustion. -/
theorem compact_graph_open_hit_borel {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {P : Set (X×Y)} (mP : MeasurableSet P)
    (comp : ∀ x,IsCompact (Prod.mk x ⁻¹' P)) {V : Set Y} (oV : IsOpen V) :
    MeasurableSet {x | ((Prod.mk x ⁻¹' P)∩V).Nonempty} := by
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let : SeparableSpace Y := SecondCountableTopology.to_separableSpace
  let H := ℕ→unitInterval
  obtain ⟨e,he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X:=Y)
  let j : X×Y→X×H := Prod.map id e
  have hj : MeasurableEmbedding j := MeasurableEmbedding.id.prodMap
    (he.continuous.measurableEmbedding he.injective)
  let B : Set (X×H) := j '' P
  have mB : MeasurableSet B := hj.measurableSet_image' mP
  have eq (x : X) : Prod.mk x ⁻¹' B = e '' (Prod.mk x ⁻¹' P) := by
    ext y
    constructor
    · rintro ⟨⟨x',z⟩,hz,heq⟩
      change (x',e z)=(x,y) at heq
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
      subst x'
      exact ⟨z,hz,h₂⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(x,z),hz,rfl⟩
  obtain ⟨V',oV',eqV⟩ := he.isInducing.isOpen_iff.mp oV
  let q : Cantor→H := cantorToHilbert
  have cq : Continuous q := cantorToHilbert_continuous
  have sq : Surjective q := cantorToHilbert_surjective
  let C : Set (X×Cantor) := (Prod.map id q) ⁻¹' B
  have mC : MeasurableSet C := mB.preimage
    (measurable_fst.prodMk (cq.measurable.comp measurable_snd))
  have openL : IsOpen (q ⁻¹' V') := oV'.preimage cq
  have compactL (x : X) : IsCompact (fibreSection C x) := by
    change IsCompact (q ⁻¹' (Prod.mk x ⁻¹' B))
    rw [eq x]
    exact ((comp x).image he.continuous).isClosed.preimage cq |>.isCompact
  have m := compact_graph_cantor_open_hit_borel mC compactL openL
  convert m using 1
  ext x
  constructor
  · rintro ⟨y,hy,hV⟩
    obtain ⟨z,hz⟩ := sq (e y)
    refine ⟨z,?_ ,?_⟩
    · change q z∈Prod.mk x ⁻¹' B
      rw [hz,eq]
      exact mem_image_of_mem e hy
    · change q z∈V'
      rw [hz]
      change y∈e ⁻¹' V'
      rwa [eqV]
  · rintro ⟨z,hz,hV⟩
    change q z∈Prod.mk x ⁻¹' B at hz
    rw [eq] at hz
    obtain ⟨y,hy,h⟩ := hz
    refine ⟨y,hy,?_⟩
    have h' : e y∈V' := by rwa [h]
    have h'' : y∈e ⁻¹' V' := h'
    rwa [eqV] at h''

theorem compact_graph_projection_borel {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {P : Set (X×Y)} (mP : MeasurableSet P)
    (comp : ∀ x,IsCompact (Prod.mk x ⁻¹' P)) : MeasurableSet (Prod.fst '' P) := by
  convert compact_graph_open_hit_borel mP comp (isOpen_univ : IsOpen (Set.univ : Set Y)) using 1
  ext x
  constructor
  · rintro ⟨⟨z,y⟩,hy,rfl⟩
    exact ⟨y,hy,mem_univ _⟩
  · rintro ⟨y,hy,_⟩
    exact ⟨(x,y),hy,rfl⟩

end InvariantsUniversality.CountableNovikov
