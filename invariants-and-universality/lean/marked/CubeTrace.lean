module

public import JPCube

@[expose] public section

open Set Function Filter MeasureTheory
open scoped Topology ENNReal

namespace InvariantsUniversality.CubeTrace

open JPCube (Cantor)

/-- Countable binary rows, with their product topology. -/
abbrev Grid := ℕ → Cantor

/-- The actual coordinates used in the Cantor-space presentation. -/
def flatten (x : Grid) : Cantor :=
  fun i => x (Nat.unpair i).1 (Nat.unpair i).2

theorem continuous_flatten : Continuous flatten := by
  apply continuous_pi
  intro i
  exact (continuous_apply (Nat.unpair i).2).comp (continuous_apply (Nat.unpair i).1)

theorem injective_flatten : Injective flatten := by
  intro x y h
  funext j k
  have he := congrFun h (Nat.pair j k)
  simpa [flatten] using he

/-- Eventual equality on one binary row. -/
def E0 (x y : Cantor) : Prop := {i | x i ≠ y i}.Finite

theorem e0_iff_eventual (x y : Cantor) : E0 x y ↔ ∃ N, ∀ k ≥ N, x k = y k := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := h.bddAbove
    refine ⟨N+1, fun k hk => ?_⟩
    by_contra hne
    have h' := hN (show k ∈ {i | x i ≠ y i} from hne)
    exact (not_le_of_gt (lt_of_lt_of_le (Nat.lt_succ_self _) hk)) h'
  · rintro ⟨N,hN⟩
    apply (Set.finite_lt_nat N).subset
    intro i hi
    exact lt_of_not_ge (fun h => hi (hN i h))

/-- The countable product of eventual equality of rows. -/
def E3 (x y : Grid) : Prop := ∀ j, E0 (x j) (y j)

/-- A row subspace equipped with the discrete, not the inherited, topology. -/
def DiscreteRow (s : Set Cantor) := {x : Cantor // x ∈ s}

instance (s : Set Cantor) : TopologicalSpace (DiscreteRow s) := ⊥
instance (s : Set Cantor) : DiscreteTopology (DiscreteRow s) := ⟨rfl⟩

/-- Underlying row of an element of the discrete space. -/
def DiscreteRow.row {s : Set Cantor} (x : DiscreteRow s) : Cantor := x.val

theorem DiscreteRow.row_injective (s : Set Cantor) :
    Injective (DiscreteRow.row (s := s)) :=
  fun _ _ h => Subtype.ext h

/-- Open cylinder of the product of discrete rows determined by an actual actualCylinder. -/
def actualCylinder {X : ℕ → Type*} {n : ℕ} (t : ∀ i : Fin n, X i.val) : Set (∀ j, X j) :=
  {x | ∀ i : Fin n, x i.val = t i}

theorem isOpen_actualCylinder {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)]
    [∀ j, DiscreteTopology (X j)] {n : ℕ} (t : ∀ i : Fin n, X i.val) :
    IsOpen (actualCylinder t) := by
  rw [show actualCylinder t = ⋂ i : Fin n, (fun x : ∀ j, X j => x i.val) ⁻¹' {t i} by
    ext x; simp [actualCylinder]]
  exact isOpen_iInter_of_finite (fun i => (isOpen_discrete _).preimage (continuous_apply i.val))

/-- The trace of a bit is recorded at each actual finite prefix. -/
def trace {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)]
    (f : (∀ j, X j) → Cantor) (k : ℕ) {n : ℕ} (t : ∀ i : Fin n, X i.val) : Prop :=
  ¬ IsMeagre ({x | f x k = true} ∩ actualCylinder t)

private theorem trace_set_congr {X : Type*} [TopologicalSpace X]
    {B C U : Set X} (h : B =ᵇ C) :
    IsMeagre (B ∩ U) ↔ IsMeagre (C ∩ U) := by
  have hBC := eventuallyEqSet_iff.mp h
  constructor
  · intro hB
    dsimp [IsMeagre] at *
    filter_upwards [hB,hBC] with x hx he
    simpa only [mem_compl_iff, mem_inter_iff, ← he] using hx
  · intro hC
    dsimp [IsMeagre] at *
    filter_upwards [hC,hBC] with x hx he
    simpa only [mem_compl_iff, mem_inter_iff, he] using hx

private theorem prefix_self {X : ℕ → Type*} (x : ∀ j, X j) (n : ℕ) :
    x ∈ actualCylinder (fun i : Fin n => x i.val) :=
  fun _ => rfl

private theorem exists_prefix_subset {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)]
    {O : Set (∀ j, X j)} (hO : IsOpen O) {x : ∀ j, X j} (hx : x ∈ O) :
    ∃ n, actualCylinder (fun i : Fin n => x i.val) ⊆ O := by
  obtain ⟨I,V,hV,hVsub⟩ := isOpen_pi_iff.mp hO x hx
  obtain ⟨N,hN⟩ := Finset.bddAbove I
  refine ⟨N+1, fun y hy => hVsub ?_⟩
  intro i hi
  have hlt : i < N+1 := Nat.lt_succ_of_le (hN hi)
  have he : y i = x i := hy ⟨i,hlt⟩
  exact he.symm ▸ (hV i hi).2

private theorem nonmeagre_open {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) : ¬ IsMeagre U := by
  intro hm
  obtain ⟨x,hx,hxc⟩ := (dense_of_mem_residual hm).exists_mem_open ho hne
  exact hx hxc

private theorem trace_sets_eq_iff {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)]
    [∀ j, DiscreteTopology (X j)] [BaireSpace (∀ j, X j)]
    [MeasurableSpace (∀ j, X j)] [BorelSpace (∀ j, X j)]
    {B C : Set (∀ j, X j)} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (∀ (n : ℕ) (t : ∀ i : Fin n, X i.val),
      ¬ IsMeagre (B ∩ actualCylinder t) ↔ ¬ IsMeagre (C ∩ actualCylinder t)) ↔ B =ᵇ C := by
  suffices sep : ∀ (P Q : Set (∀ j, X j)), MeasurableSet P → MeasurableSet Q →
      ¬ IsMeagre (P \ Q) →
      ∃ (n : ℕ) (t : ∀ i : Fin n, X i.val),
        (¬ IsMeagre (P ∩ actualCylinder t)) ∧ IsMeagre (Q ∩ actualCylinder t) by
    constructor
    · intro h
      have h1 : IsMeagre (B \ C) := by
        by_contra hh
        obtain ⟨n,t,hn,hm⟩ := sep B C hB hC hh
        exact (h n t).mp hn hm
      have h2 : IsMeagre (C \ B) := by
        by_contra hh
        obtain ⟨n,t,hn,hm⟩ := sep C B hC hB hh
        exact (h n t).mpr hn hm
      apply eventuallyEqSet_iff.mpr
      filter_upwards [h1,h2] with x h1x h2x
      exact ⟨fun hb => by_contra fun hc => h1x ⟨hb,hc⟩,
        fun hc => by_contra fun hb => h2x ⟨hc,hb⟩⟩
    · intro h n t
      exact not_congr (trace_set_congr (U := actualCylinder t) h)
  intro P Q hP hQ h
  obtain ⟨O,hOo,hOeq⟩ := (hP.diff hQ).residualEq_isOpen
  have hOne : O.Nonempty := by
    by_contra hn
    have hs : P \ Q =ᵇ (∅ : Set (∀ j, X j)) := by
      simpa [Set.not_nonempty_iff_eq_empty.mp hn] using hOeq
    exact h (eventuallyEqSet_empty.mp hs)
  obtain ⟨x,hx⟩ := hOne
  obtain ⟨n,hn⟩ := exists_prefix_subset hOo hx
  let t : ∀ i : Fin n, X i.val := fun i => x i.val
  have hnr : ¬ IsMeagre (actualCylinder t) :=
    nonmeagre_open (isOpen_actualCylinder t) ⟨x,prefix_self x n⟩
  refine ⟨n,t,?_,?_⟩
  · intro hm
    have hm' := hm.mono (show (P \ Q) ∩ actualCylinder t ⊆ P ∩ actualCylinder t from
      fun _ h' => ⟨h'.1.1,h'.2⟩)
    have hme := (trace_set_congr (U := actualCylinder t) hOeq).mp hm'
    apply hnr
    exact hme.mono (show actualCylinder t ⊆ O ∩ actualCylinder t from fun _ hz => ⟨hn hz,hz⟩)
  · dsimp [IsMeagre]
    filter_upwards [eventuallyEqSet_iff.mp hOeq] with z hz
    intro he
    exact (hz.mpr (hn he.2)).2 he.1

/-- Exact finite-trace recovery: equality at every finite prefix and bit is
equivalent to comeager agreement of Borel Cantor labels. -/
theorem trace_iff_residual_eq {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)]
    [∀ j, DiscreteTopology (X j)] [BaireSpace (∀ j, X j)]
    [MeasurableSpace (∀ j, X j)] [BorelSpace (∀ j, X j)]
    {f g : (∀ j, X j) → Cantor} (hf : Measurable f) (hg : Measurable g) :
    (∀ (n k : ℕ) (t : ∀ i : Fin n, X i.val), trace f k t ↔ trace g k t) ↔
      ∀ᶠ x in residual (∀ j, X j), f x = g x := by
  have hm (h : (∀ j, X j) → Cantor) (hh : Measurable h) (k : ℕ) :
      MeasurableSet {x | h x k = true} :=
    (measurableSet_singleton true).preimage ((measurable_pi_apply k).comp hh)
  constructor
  · intro h
    have hloc : ∀ k : ℕ, ∀ᶠ x in residual (∀ j, X j), f x k = g x k := by
      intro k
      have he := (trace_sets_eq_iff (hm f hf k) (hm g hg k)).mp
        (fun n t => h n k t)
      filter_upwards [eventuallyEqSet_iff.mp he] with x hx
      change (f x k = true ↔ g x k = true) at hx
      cases hfx : f x k <;> cases hgx : g x k <;> simp_all
    exact (eventually_countable_forall.mpr hloc).mono (fun x hx => funext hx)
  · intro h n k t
    have he : {x | f x k = true} =ᵇ {x | g x k = true} := by
      apply eventuallyEqSet_iff.mpr
      filter_upwards [h] with x hx
      exact Iff.of_eq (congrArg (fun v : Cantor => v k = true) hx)
    exact (trace_sets_eq_iff (hm f hf k) (hm g hg k)).mpr he n t

open scoped Classical in
/-- Every selected input bit fills exactly one free slot of the same row. -/
noncomputable def fillRow {F : Set ℕ} (r : ℕ ≃ F) (a x : Cantor) : Cantor :=
  fun i => if h : i ∈ F then x (r.symm ⟨i,h⟩) else a i

@[simp] theorem fillRow_slot {F : Set ℕ} (r : ℕ ≃ F) (a x : Cantor) (k : ℕ) :
    fillRow r a x (r k).val = x k := by
  classical
  simp [fillRow, (r k).property]

theorem continuous_fillRow {F : Set ℕ} (r : ℕ ≃ F) (a : Cantor) :
    Continuous (fillRow r a) := by
  classical
  apply continuous_pi
  intro i
  by_cases h : i ∈ F
  · simpa [fillRow,h] using
      (continuous_apply (r.symm ⟨i,h⟩) : Continuous (fun x : Cantor => x (r.symm ⟨i,h⟩)))
  · simpa [fillRow,h] using (continuous_const : Continuous (fun _ : Cantor => a i))

theorem injective_fillRow {F : Set ℕ} (r : ℕ ≃ F) (a : Cantor) :
    Injective (fillRow r a) := by
  intro x y h
  funext k
  simpa using congrFun h (r k).val

/-- The full indexed disagreement set is preserved by the free-slot injection. -/
theorem fillRow_disagreements {F : Set ℕ} (r : ℕ ≃ F) (a x y : Cantor) :
    {i | fillRow r a x i ≠ fillRow r a y i} =
      (fun k => (r k).val) '' {i | x i ≠ y i} := by
  classical
  ext i
  constructor
  · intro h
    by_cases hi : i ∈ F
    · refine ⟨r.symm ⟨i,hi⟩, ?_, ?_⟩
      · simpa [fillRow, hi] using h
      · exact congrArg Subtype.val (r.apply_symm_apply ⟨i,hi⟩)
    · exact False.elim (h (by simp [fillRow,hi]))
  · rintro ⟨k,hk,rfl⟩
    simpa using hk

theorem fillRow_e0 {F : Set ℕ} (r : ℕ ≃ F) (a x y : Cantor) :
    E0 (fillRow r a x) (fillRow r a y) ↔ E0 x y := by
  unfold E0
  rw [fillRow_disagreements]
  exact finite_image_iff ((Subtype.val_injective.comp r.injective).injOn)

private def canonicalColumn (i : ℕ) : ℕ := (Nat.unpair i).1

private theorem canonicalColumn_inf : JPCube.ColumnInfinite canonicalColumn := by
  intro j
  have hinj : Injective (Nat.pair j) := fun _ _ h => (Nat.pair_eq_pair.mp h).2
  apply (infinite_range_of_injective hinj).mono
  rintro _ ⟨k,rfl⟩
  simp [canonicalColumn]

private theorem freeSlots_inf {F : Set ℕ} (hF : JPCube.LocalFree canonicalColumn F) (j : ℕ) :
    ({k | Nat.pair j k ∈ F} : Set ℕ).Infinite := by
  apply Set.Infinite.of_image (Nat.pair j)
  apply (hF j).mono
  rintro i ⟨hiF,hij⟩
  have hrow : (Nat.unpair i).1 = j := hij
  refine ⟨(Nat.unpair i).2, ?_, ?_⟩
  · change Nat.pair j (Nat.unpair i).2 ∈ F
    rw [← hrow, Nat.pair_unpair]
    exact hiF
  · rw [← hrow, Nat.pair_unpair]

/-- A single continuously filled rowwise copy into any Borel set of positive
category or Haar size; restriction preserves and reflects eventual equality
in each row separately. -/
theorem exists_rowwise_copy {A : Set Cantor} (hA : MeasurableSet A)
    (hpositive : ¬ IsMeagre A ∨ 0 < JPCube.fairHaar A) :
    ∃ e : ℕ → Cantor → Cantor,
      (∀ j, Continuous (e j) ∧ Injective (e j) ∧ ∀ x y, E0 (e j x) (e j y) ↔ E0 x y) ∧
      ∀ x : Grid, flatten (fun j => e j (x j)) ∈ A := by
  classical
  have h :=
    hpositive.elim (JPCube.exists_cube_of_nonmeagre canonicalColumn_inf hA)
      (JPCube.exists_cube_of_pos_haar canonicalColumn_inf hA)
  obtain ⟨c,F,hF,hc⟩ := h
  let S : ℕ → Set ℕ := fun j => {k | Nat.pair j k ∈ F}
  have hS (j : ℕ) : Infinite (S j) := (freeSlots_inf hF j).to_subtype
  have hEquiv (j : ℕ) : Nonempty (ℕ ≃ S j) := by
    let : Infinite (S j) := hS j
    exact nonempty_equiv_of_countable
  let r : ∀ j, ℕ ≃ S j := fun j => Classical.choice (hEquiv j)
  let e : ℕ → Cantor → Cantor := fun j => fillRow (r j) (fun k => c (Nat.pair j k))
  refine ⟨e, ?_, ?_⟩
  · intro j
    exact ⟨continuous_fillRow _ _,injective_fillRow _ _,fillRow_e0 _ _⟩
  · intro x
    apply hc
    intro i hi
    change fillRow (r (Nat.unpair i).1) (fun k => c (Nat.pair (Nat.unpair i).1 k))
      (x (Nat.unpair i).1) (Nat.unpair i).2 = c i
    have hnot : (Nat.unpair i).2 ∉ S (Nat.unpair i).1 := by
      simpa [S,Nat.pair_unpair] using hi
    simp [fillRow,hnot,Nat.pair_unpair]

abbrev OrbitRow (x : Cantor) := DiscreteRow {y | E0 x y}
abbrev CubeOrbitRow (e : Cantor → Cantor) (x : Cantor) :=
  DiscreteRow {y | E0 (e x) y ∧ y ∈ range e}

noncomputable def orbitRowHomeo {e : Cantor → Cantor} (hi : Injective e)
    (he : ∀ x y, E0 (e x) (e y) ↔ E0 x y) (x : Cantor) :
    OrbitRow x ≃ₜ CubeOrbitRow e x := by
  let F : OrbitRow x → CubeOrbitRow e x :=
    fun y => ⟨e y.row, (he x y.row).mpr y.property, ⟨y.row,rfl⟩⟩
  have hf : Bijective F := by
    constructor
    · intro u v h
      exact DiscreteRow.row_injective _ (hi (congrArg DiscreteRow.row h))
    · intro y
      obtain ⟨z,hz⟩ := y.property.2
      have hzE : E0 (e x) (e z) := hz.symm ▸ y.property.1
      refine ⟨⟨z,(he x z).mp hzE⟩, ?_⟩
      exact DiscreteRow.row_injective _ hz
  exact Homeomorph.mk (Equiv.ofBijective F hf) continuous_of_discreteTopology
    continuous_of_discreteTopology

@[simp] theorem orbitRowHomeo_row {e : Cantor → Cantor} (hi : Injective e)
    (he : ∀ x y, E0 (e x) (e y) ↔ E0 x y) (x : Cantor) (y : OrbitRow x) :
    (orbitRowHomeo hi he x y).row = e y.row := rfl

abbrev sourceOrbit (x : Grid) : Type := ∀ j, OrbitRow (x j)
abbrev relativeOrbit (e : ℕ → Cantor → Cantor) (x : Grid) : Type :=
  ∀ j, CubeOrbitRow (e j) (x j)

/-- On each product of discrete orbit classes, the copy is onto the corresponding
orbit *relative to the row ranges*, not onto the full ambient orbit. -/
noncomputable def orbitHomeo {e : ℕ → Cantor → Cantor} (hi : ∀ j, Injective (e j))
    (he : ∀ j x y, E0 (e j x) (e j y) ↔ E0 x y) (x : Grid) :
    sourceOrbit x ≃ₜ relativeOrbit e x :=
  Homeomorph.piCongrRight fun j => orbitRowHomeo (hi j) (he j) (x j)

@[simp] theorem orbitHomeo_row {e : ℕ → Cantor → Cantor}
    (hi : ∀ j, Injective (e j)) (he : ∀ j x y, E0 (e j x) (e j y) ↔ E0 x y)
    (x : Grid) (y : sourceOrbit x) (j : ℕ) :
    ((orbitHomeo hi he x y) j).row = e j ((y j).row) :=
  orbitRowHomeo_row (hi j) (he j) (x j) (y j)

theorem preimage_prefix_piCongrRight {X Y : ℕ → Type*}
    [∀ j, TopologicalSpace (X j)] [∀ j, TopologicalSpace (Y j)]
    (e : ∀ j, X j ≃ₜ Y j) {n : ℕ} (t : ∀ i : Fin n, X i.val) :
    (Homeomorph.piCongrRight e) ⁻¹' actualCylinder (fun i => e i.val (t i)) = actualCylinder t := by
  ext x
  constructor
  · intro h i
    exact (e i.val).injective (h i)
  · intro h i
    exact congrArg (e i.val) (h i)

theorem isMeagre_homeo_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (D : Set Y) : IsMeagre (e ⁻¹' D) ↔ IsMeagre D := by
  constructor
  · intro h
    have h' := h.preimage_of_isOpenMap e.symm.continuous e.symm.isOpenMap
    simpa [preimage_preimage,Function.comp_def] using h'
  · exact IsMeagre.preimage_of_isOpenMap e.continuous e.isOpenMap

/-- Every individual finite trace is unchanged by product-wise homeomorphisms. -/
theorem trace_piCongrRight {X Y : ℕ → Type*}
    [∀ j, TopologicalSpace (X j)] [∀ j, TopologicalSpace (Y j)]
    (e : ∀ j, X j ≃ₜ Y j) (f : (∀ j, Y j) → Cantor) (k : ℕ) {n : ℕ}
    (t : ∀ i : Fin n, X i.val) :
    trace (f ∘ Homeomorph.piCongrRight e) k t ↔ trace f k (fun i => e i.val (t i)) := by
  have h :
      (Homeomorph.piCongrRight e) ⁻¹'
          ({y | f y k = true} ∩ actualCylinder (fun i => e i.val (t i))) =
      {x | (f ∘ Homeomorph.piCongrRight e) x k = true} ∩ actualCylinder t := by
    rw [preimage_inter,preimage_prefix_piCongrRight]
    rfl
  unfold trace
  rw [← h,isMeagre_homeo_preimage]

/-- In an open actual cylinder, the ambient intersection test is exactly the
relative-cylinder test. -/
theorem trace_iff_relative {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)]
    [∀ j, DiscreteTopology (X j)] (f : (∀ j, X j) → Cantor) (k : ℕ) {n : ℕ}
    (t : ∀ i : Fin n, X i.val) :
    trace f k t ↔ ¬ IsMeagre {y : actualCylinder t | f y.val k = true} := by
  unfold trace
  apply not_congr
  constructor
  · intro h
    have h' := h.preimage_of_isOpenMap
      (f := (Subtype.val : actualCylinder t → (∀ j, X j)))
      continuous_subtype_val (isOpen_actualCylinder t).isOpenMap_subtype_val
    apply h'.mono
    intro y hy
    show y.val ∈ {x | f x k = true} ∩ actualCylinder t
    exact ⟨hy,y.property⟩
  · intro h
    apply h.image_val.mono
    intro y hy
    exact ⟨(⟨y,hy.2⟩ : actualCylinder t),hy.1,rfl⟩

/-- A Borel Cantor-valued map, with the domain's Borel structure named
explicitly rather than choosing ambient pointwise product instances. -/
def BorelLabel {X : Type*} [TopologicalSpace X] (f : X → Cantor) : Prop :=
  @Measurable X Cantor (borel X) _ f

theorem trace_recovers_relative_cube_labels {e : ℕ → Cantor → Cantor}
    (hi : ∀ j, Injective (e j)) (he : ∀ j x y, E0 (e j x) (e j y) ↔ E0 x y)
    (x : Grid) {f g : relativeOrbit e x → Cantor} (hf : BorelLabel f) (hg : BorelLabel g) :
    (∀ (n k : ℕ) (t : ∀ i : Fin n, OrbitRow (x i.val)),
      trace (f ∘ orbitHomeo hi he x) k t ↔ trace (g ∘ orbitHomeo hi he x) k t) ↔
      ∀ᶠ y in residual (relativeOrbit e x), f y = g y := by
  let : MeasurableSpace (sourceOrbit x) := borel _
  let : MeasurableSpace (relativeOrbit e x) := borel _
  have : BorelSpace (∀ j, OrbitRow (x j)) := ⟨rfl⟩
  have : BorelSpace (relativeOrbit e x) := ⟨rfl⟩
  have hcont : Measurable (orbitHomeo hi he x : sourceOrbit x → relativeOrbit e x) :=
    (orbitHomeo hi he x).continuous.measurable
  have hfm : Measurable (f ∘ orbitHomeo hi he x) := (show Measurable f from hf).comp hcont
  have hgm : Measurable (g ∘ orbitHomeo hi he x) := (show Measurable g from hg).comp hcont
  rw [trace_iff_residual_eq hfm hgm]
  change {y | f (orbitHomeo hi he x y) = g (orbitHomeo hi he x y)} ∈ residual (sourceOrbit x) ↔
    {y | f y = g y} ∈ residual (relativeOrbit e x)
  rw [← (orbitHomeo hi he x).residual_map_eq]
  rfl

/-- On every positive category or Haar context, place a rowwise copy and
retain the exact finite trace comparison on every relative orbit. -/
theorem exists_trace_preserving_copy {A : Set Cantor} (hA : MeasurableSet A)
    (hpositive : ¬ IsMeagre A ∨ 0 < JPCube.fairHaar A) :
    ∃ e : ℕ → Cantor → Cantor,
      (∀ j, Continuous (e j) ∧ Injective (e j) ∧ ∀ x y, E0 (e j x) (e j y) ↔ E0 x y) ∧
      (∀ x : Grid, flatten (fun j => e j (x j)) ∈ A) ∧
      ∀ x, ∃ H : sourceOrbit x ≃ₜ relativeOrbit e x,
        (∀ y j, (H y j).row = e j ((y j).row)) ∧
        ∀ f g : relativeOrbit e x → Cantor, BorelLabel f → BorelLabel g →
          ((∀ (n k : ℕ) (t : ∀ i : Fin n, OrbitRow (x i.val)),
            trace (f ∘ H) k t ↔ trace (g ∘ H) k t) ↔
            ∀ᶠ y in residual (relativeOrbit e x), f y = g y) := by
  obtain ⟨e,he,hA'⟩ := exists_rowwise_copy hA hpositive
  let hi := fun j => (he j).2.1
  let hE := fun j => (he j).2.2
  refine ⟨e,he,hA',fun x => ⟨orbitHomeo hi hE x, ?_, ?_⟩⟩
  · exact orbitHomeo_row hi hE x
  · intro f g hf hg
    exact trace_recovers_relative_cube_labels hi hE x hf hg

end InvariantsUniversality.CubeTrace

end
