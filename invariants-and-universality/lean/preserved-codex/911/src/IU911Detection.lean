import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.PiNat

/-! Coanalytic detection of sigma-compact sections of a Borel graph.
We code a bad section by a sequence of points in a closed Polish presentation. -/

namespace InvariantsUniversality.OrbitCompact

open Set Function Topology TopologicalSpace MeasureTheory
open scoped Classical

universe u v w
variable {W : Type u} [TopologicalSpace W] [PolishSpace W]
  {H : Type v} [TopologicalSpace H] [T2Space H]

/-- On every basic open met by the sequence, the closure of its image leaves the section. -/
def Escapes (f : W → H) (A : Set H) (V : Set (Set W)) (s : ℕ → W) (t : V → H) : Prop :=
  ∀ U : V, ∀ n, s n ∈ U.val →
    t U ∉ A ∧ t U ∈ closure (f '' (range s ∩ U.val))

theorem escapes_not_sigmaCompact {D : Set W} (cl : IsClosed D)
    {f : W → H} (cf : Continuous f) {V : Set (Set W)} (basis : IsTopologicalBasis V)
    {s : ℕ → W} (hs : range s ⊆ D) {t : V → H} (hit : Escapes f (f '' D) V s t) :
    ¬ IsSigmaCompact (f '' D) := by
  rintro ⟨K, cK, cov⟩
  let F := closure (range s)
  let : PolishSpace F := isClosed_closure.polishSpace
  let : Nonempty F := ⟨⟨s 0, subset_closure (mem_range_self _)⟩⟩
  let L (i : ℕ) := (fun w : F => f w.val) ⁻¹' K i
  have cL (i : ℕ) : IsClosed (L i) :=
    (cK i).isClosed.preimage (cf.comp continuous_subtype_val)
  have uL : (⋃ i, L i) = univ := by
    apply eq_univ_of_forall
    intro w
    have hw : f w.val ∈ f '' D := mem_image_of_mem _ (closure_minimal hs cl w.property)
    rw [← cov] at hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, w, hw⟩ := nonempty_interior_of_iUnion_of_closed cL uL
  obtain ⟨O, oO, eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := L i))
  have wo : w.val ∈ O := show w ∈ Subtype.val ⁻¹' O by rwa [eq]
  obtain ⟨U, hU, wu, sub⟩ := basis.exists_subset_of_mem_open wo oO
  obtain ⟨_, h, n, rfl⟩ := mem_closure_iff.mp w.property U (basis.isOpen hU) wu
  obtain ⟨bad, inCl⟩ := hit ⟨U, hU⟩ n h
  have inc : f '' (range s ∩ U) ⊆ K i := by
    rintro _ ⟨a, ⟨ha, hu⟩, rfl⟩
    let b : F := ⟨a, subset_closure ha⟩
    have hb : b ∈ Subtype.val ⁻¹' O := sub hu
    rw [eq] at hb
    exact (show b ∈ L i from interior_subset hb)
  apply bad
  rw [← cov]
  exact mem_iUnion.mpr ⟨i, closure_minimal inc (cK i).isClosed inCl⟩

omit [T2Space H] in
theorem sigma_add_compact {A K : Set H} (hA : IsSigmaCompact A) (hK : IsCompact K) :
    IsSigmaCompact (A ∪ K) := by
  obtain ⟨A', cA, eq⟩ := hA
  refine ⟨fun n => A' n ∪ K, fun n => (cA n).union hK, ?_⟩
  rw [← iUnion_union, eq]

omit [T2Space H] in
/-- Remove all basic opens on which the image is covered inside the section
by countably many compacts. A dense sequence in the remainder suffices. -/
theorem exists_escapes [CompactSpace H] [Nonempty H] {D : Set W}
    {f : W → H} (cf : Continuous f) {V : Set (Set W)} (ct : V.Countable)
    (basis : IsTopologicalBasis V) (bad : ¬ IsSigmaCompact (f '' D)) :
    ∃ (s : ℕ → W) (t : V → H), range s ⊆ D ∧ Escapes f (f '' D) V s t := by
  let small (U : V) := ∃ K, IsSigmaCompact K ∧ K ⊆ f '' D ∧ f '' (D ∩ U.val) ⊆ K
  let : Countable V := ct.to_subtype
  choose K cK sub cov using fun U : {U : V // small U} => U.property
  let A := ⋃ i, K i
  have cA : IsSigmaCompact A := isSigmaCompact_iUnion K cK
  have subA : A ⊆ f '' D := iUnion_subset sub
  let R := D ∩ f ⁻¹' Aᶜ
  have ne : R.Nonempty := by
    by_contra hn
    apply bad
    have e : f '' D = A := by
      refine Subset.antisymm ?_ subA
      rintro _ ⟨x, hx, rfl⟩
      by_contra nx
      exact hn ⟨x, hx, nx⟩
    rwa [e]
  obtain ⟨L, ctL, subL, dense⟩ := exists_countable_dense_subset R
  have neL : L.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, closure_empty] at dense
    exact ne.ne_empty (eq_empty_of_subset_empty dense)
  obtain ⟨s, rfl⟩ := ctL.exists_eq_range neL
  have ex (U : V) : ∃ y : H, ∀ n, s n ∈ U.val →
      y ∉ f '' D ∧ y ∈ closure (f '' (range s ∩ U.val)) := by
    by_cases h : ∃ n, s n ∈ U.val
    · obtain ⟨n, hn⟩ := h
      let T := closure (f '' (range s ∩ U.val))
      have escape : ¬ T ⊆ f '' D := by
        intro hT
        have hsmall : small U := by
          refine ⟨A ∪ T, sigma_add_compact cA isClosed_closure.isCompact, union_subset subA hT, ?_⟩
          rintro _ ⟨x, ⟨hx, hu⟩, rfl⟩
          by_cases ha : f x ∈ A
          · exact Or.inl ha
          right
          apply image_closure_subset_closure_image cf
          refine ⟨x, ?_, rfl⟩
          apply mem_closure_iff.mpr
          intro O oO xo
          obtain ⟨a, ⟨ao, au⟩, as⟩ := mem_closure_iff.mp (dense ⟨hx, ha⟩)
            (O ∩ U.val) (oO.inter (basis.isOpen U.property)) ⟨xo, hu⟩
          exact ⟨a, ao, as, au⟩
        have hh := subL (mem_range_self n)
        exact hh.2 (mem_iUnion.mpr ⟨⟨U, hsmall⟩, cov _ ⟨s n, ⟨hh.1, hn⟩, rfl⟩⟩)
      obtain ⟨y, hy, ny⟩ := not_subset.mp escape
      exact ⟨y, fun _ _ => ⟨ny, hy⟩⟩
    · exact ⟨Classical.arbitrary H, fun n hn => (h ⟨n, hn⟩).elim⟩
  choose t ht using ex
  exact ⟨s, t, subL.trans inter_subset_left, ht⟩

variable [MeasurableSpace W] [BorelSpace W] [PolishSpace H]
  [MeasurableSpace H] [BorelSpace H]

omit [PolishSpace W] [T2Space H] in
/-- The closure in the escape test is read with countably many open hits. -/
theorem closure_test_borel {A : Type*} [MeasurableSpace A]
    {s : A → ℕ → W} (ms : ∀ n, Measurable fun a => s a n)
    {y : A → H} (my : Measurable y) {f : W → H} (cf : Continuous f)
    {U : Set W} (ou : IsOpen U) :
    MeasurableSet {a | y a ∈ closure (f '' (range (s a) ∩ U))} := by
  obtain ⟨B, ct, _, basis⟩ := exists_countable_basis H
  let : Countable B := ct.to_subtype
  have eq : {a | y a ∈ closure (f '' (range (s a) ∩ U))} =
      {a | ∀ V : B, y a ∈ V.val → ∃ n, s a n ∈ U ∧ f (s a n) ∈ V.val} := by
    ext a
    constructor
    · intro h V hv
      obtain ⟨_, hv', _, ⟨⟨n, rfl⟩, hu⟩, rfl⟩ :=
        basis.mem_closure_iff.mp h _ V.property hv
      exact ⟨n, hu, hv'⟩
    · intro h
      apply basis.mem_closure_iff.mpr
      intro V hv hV
      obtain ⟨n, hu, hn⟩ := h ⟨V, hv⟩ hV
      exact ⟨_, hn, s a n, ⟨mem_range_self _, hu⟩, rfl⟩
  rw [eq, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro V
  have mv := (basis.isOpen V.property).measurableSet
  apply MeasurableSet.imp (mv.preimage my)
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n =>
    (ou.measurableSet.preimage (ms n)).inter (mv.preimage (cf.measurable.comp (ms n)))

variable {Z : Type w} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

omit [T2Space H] in
/-- For a compact Polish target, a continuous presentation of the graph
makes each section the image of a closed set in one Polish witness space. -/
theorem analytic_bad_compact [CompactSpace H] [Nonempty H]
    {P : Set (Z × H)} (mP : MeasurableSet P) {f : W → Z × H} (cf : Continuous f)
    (rf : range f = P) : AnalyticSet {z | ¬ IsSigmaCompact (Prod.mk z ⁻¹' P)} := by
  obtain ⟨V, ct, _, basis⟩ := exists_countable_basis W
  let : Countable V := ct.to_subtype
  let D (z : Z) := (Prod.fst ∘ f) ⁻¹' {z}
  let g := Prod.snd ∘ f
  have cg : Continuous g := continuous_snd.comp cf
  have eqD (z : Z) : g '' D z = Prod.mk z ⁻¹' P := by
    rw [← rf]
    ext y
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, Prod.ext hb rfl⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, congrArg Prod.fst hb, congrArg Prod.snd hb⟩
  let A := Z × (ℕ → W) × (V → H)
  let Q : Set A := {a | (∀ n, (f (a.2.1 n)).1 = a.1) ∧
    Escapes g (Prod.mk a.1 ⁻¹' P) V a.2.1 a.2.2}
  have mq : MeasurableSet Q := by
    have ms (n : ℕ) : Measurable fun a : A => a.2.1 n :=
      (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
    have mt (U : V) : Measurable fun a : A => a.2.2 U :=
      (measurable_pi_apply U).comp (measurable_snd.comp measurable_snd)
    unfold Q Escapes
    rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
    refine MeasurableSet.inter (MeasurableSet.iInter fun n =>
      measurableSet_eq_fun ((continuous_fst.comp cf).measurable.comp (ms n)) measurable_fst) ?_
    apply MeasurableSet.iInter
    intro U
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    have ou := basis.isOpen U.property
    apply MeasurableSet.imp (ou.measurableSet.preimage (ms n))
    exact (mP.compl.preimage (measurable_fst.prodMk (mt U))).inter
      (closure_test_borel (s := fun a : A => a.2.1) ms (mt U) cg ou)
  have eq : {z | ¬ IsSigmaCompact (Prod.mk z ⁻¹' P)} = Prod.fst '' Q := by
    ext z
    constructor
    · intro bad
      change ¬ IsSigmaCompact (Prod.mk z ⁻¹' P) at bad
      rw [← eqD] at bad
      obtain ⟨s, t, hs, ht⟩ := exists_escapes cg ct basis bad
      rw [eqD] at ht
      exact ⟨(z, s, t), ⟨fun n => hs (mem_range_self n), ht⟩, rfl⟩
    · rintro ⟨⟨x, s, t⟩, ⟨hs, ht⟩, rfl⟩
      change ¬ IsSigmaCompact (Prod.mk x ⁻¹' P)
      change Escapes g (Prod.mk x ⁻¹' P) V s t at ht
      rw [← eqD] at ht ⊢
      have cl : IsClosed (D x) := isClosed_singleton.preimage (continuous_fst.comp cf)
      exact escapes_not_sigmaCompact cl cg basis (range_subset_iff.mpr hs) ht
  rw [eq]
  exact mq.analyticSet_image measurable_fst

/-- The bad parameters of any Borel field with Polish target are analytic.
Embedding the target in the Hilbert cube preserves and reflects sigma compactness. -/
theorem analytic_bad_sections {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {P : Set (Z × Y)} (mP : MeasurableSet P) :
    AnalyticSet {z | ¬ IsSigmaCompact (Prod.mk z ⁻¹' P)} := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  let : SeparableSpace Y := SecondCountableTopology.to_separableSpace
  obtain ⟨e, he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Y)
  let j : Z × Y → Z × (ℕ → unitInterval) := Prod.map id e
  have hj : MeasurableEmbedding j :=
    MeasurableEmbedding.id.prodMap (he.continuous.measurableEmbedding he.injective)
  have mq := hj.measurableSet_image' mP
  obtain ⟨W, tw, pw, f, cf, rf⟩ := analyticSet_iff_exists_polishSpace_range.mp mq.analyticSet
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  have eq : {z | ¬ IsSigmaCompact (Prod.mk z ⁻¹' P)} =
      {z | ¬ IsSigmaCompact (Prod.mk z ⁻¹' (j '' P))} := by
    ext z
    have h : Prod.mk z ⁻¹' (j '' P) = e '' (Prod.mk z ⁻¹' P) := by
      ext y
      constructor
      · rintro ⟨⟨x, u⟩, hp, hh⟩
        change (x, e u) = (z, y) at hh
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
        exact ⟨u, hp, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(z, u), hu, rfl⟩
    simp only [mem_ofPred_eq, h, ← he.isSigmaCompact_iff]
  rw [eq]
  exact analytic_bad_compact mq cf rf

end InvariantsUniversality.OrbitCompact
