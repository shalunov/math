import PowerDefs

/-! §2.4.1, lines 914–926. The Baire argument runs on a product of countable
discrete sets. The conclusion is residual in a different space, the actual product
of closed subspaces of X. -/
namespace InvariantsUniversality.ThirdPower
open Set Filter Topology TopologicalSpace
universe u v w
variable {X : Type u} {Y : Type v} {A : ℕ → Type w}

/-- Baire supplies one piece dense on an exact finite prefix cylinder.
We take the closures *after* pulling back to the discrete product. -/
theorem cylinder [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
    [∀ i, Nonempty (A i)] (S : ℕ → Set (∀ i, A i)) (cover : ∀ a, ∃ n, a ∈ S n) :
    ∃ (n k : ℕ) (a : ∀ i, A i), ∀ b : ∀ i, A i, (∀ i, i < k → b i = a i) → b ∈ closure (S n) := by
  have full : (⋃ n, closure (S n)) = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨n, hn⟩ := cover a
    exact mem_iUnion.mpr ⟨n, subset_closure hn⟩
  obtain ⟨n, a, ha⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_closure) full
  have hn := mem_interior_iff_mem_nhds.mp ha
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨I, hI, V, hV, sub⟩ := hn
  obtain ⟨m, hm⟩ := hI.bddAbove
  refine ⟨n, m+1, a, fun b hb => sub ?_⟩
  intro i hi
  rw [hb i (Nat.lt_succ_of_le (hm hi))]
  exact mem_of_mem_nhds (hV i)

variable [TopologicalSpace X] {C : ℕ → Set X}

theorem continuous_paste {k : ℕ} (a : ℕ → X) : Continuous (paste (C := C) (k := k) a) := by
  apply continuous_pi
  intro i
  by_cases h : k ≤ i
  · simp only [paste_tail _ _ h]
    exact continuous_subtype_val.comp (continuous_apply (⟨i,h⟩ : {n : ℕ // k ≤ n}))
  · simp only [paste_initial _ _ (lt_of_not_ge h)]
    exact continuous_const

/-- Carry density on the exact discrete cylinder to its section in the closed tail.
The continuous tail projection is used only for pulling back open sets.
Its range with any given prefix is dense by coordinatewise density. -/
theorem dense_tail [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
    (d : ∀ i, A i → ↥(C i)) (hd : ∀ i, DenseRange (d i))
    (a : ∀ i, A i) (k : ℕ) (G : Set (ℕ → X))
    (cyl : ∀ b : ∀ i, A i, (∀ i, i < k → b i = a i) →
      b ∈ closure {z : ∀ i, A i | (fun i => (d i (z i)).val) ∈ G}) :
    Dense (paste (C := C) (k := k) (fun i => (d i (a i)).val) ⁻¹' G) := by
  let J := {n : ℕ // k ≤ n}
  let q (b : ∀ i, A i) : Tail C k := fun i => d i (b i)
  have cq : Continuous q := continuous_pi fun i =>
    (show Continuous (d i) from continuous_of_discreteTopology).comp (continuous_apply i.val)
  let W := (Iio k).pi (fun i => {a i})
  have oW : IsOpen W := isOpen_set_pi (finite_Iio k) (fun _ _ => isOpen_discrete _)
  apply dense_iff_inter_open.mpr
  intro U oU neU
  have dr : DenseRange (Pi.map (fun i : J => d i.val)) := DenseRange.piMap fun i => hd i.val
  obtain ⟨u,hu⟩ := dr.exists_mem_open oU neU
  let b (i : ℕ) : A i := if h : k ≤ i then u ⟨i,h⟩ else a i
  have hb (i : ℕ) (hi : i < k) : b i = a i := by simp [b, Nat.not_le.mpr hi]
  have hq : q b = Pi.map (fun i : J => d i.val) u := by
    funext i
    simp only [q, b, i.property, dite_true, Pi.map]
  obtain ⟨z, ⟨hzW,hzU⟩, hzG⟩ := mem_closure_iff.mp (cyl b hb)
    (W ∩ q ⁻¹' U) (oW.inter (oU.preimage cq))
    ⟨fun i hi => hb i hi, show q b ∈ U from hq.symm ▸ hu⟩
  refine ⟨q z, hzU, ?_⟩
  have eq : paste (fun i => (d i (a i)).val) (q z) = (fun i => (d i (z i)).val) := by
    funext i
    by_cases h : k ≤ i
    · simp only [paste_tail _ _ h, q]
    · have hi : z i = a i := hzW i (Nat.lt_of_not_ge h)
      simp only [paste_initial _ _ (lt_of_not_ge h), hi]
  exact mem_preimage.mpr (eq.symm ▸ hzG)

variable {E : X → X → Prop}

/-- Choose a countable dense subset of the actual class, with the same closure. -/
theorem representatives [PolishSpace X] (e : Equivalence E) (x : X) :
    ∃ D : Set X, D.Countable ∧ D.Nonempty ∧ D ⊆ {z | E z x} ∧ cls E x ⊆ closure D := by
  obtain ⟨D, count, sub, dense⟩ := exists_countable_dense_subset {z | E z x}
  exact ⟨D, count, Set.Nonempty.of_closure ⟨x,dense (e.refl _)⟩, sub,
    closure_minimal dense isClosed_closure⟩


/-- Work with the actual representatives in each coordinate, re-topologized
discretely. The maps into the closed coordinates use the original topology of X. -/
theorem select_section [PolishSpace X] (e : Equivalence E) (t : ℕ → X)
    (G : ℕ → Set (ℕ → X)) (cover : ∀ z, power E z t → z ∈ ⋃ n, G n) :
    ∃ (n k : ℕ) (a : ℕ → X), power E a t ∧
      Dense (paste (C := fun i => cls E (t i)) (k := k) a ⁻¹' G n) := by
  choose D count ne sub dense using fun i => representatives e (t i)
  let C := fun i => cls E (t i)
  let (i : ℕ) : Countable ↥(D i) := (count i).to_subtype
  let (i : ℕ) : Nonempty ↥(D i) := (ne i).to_subtype
  let (i : ℕ) : TopologicalSpace ↥(D i) := ⊥
  let (i : ℕ) : DiscreteTopology ↥(D i) := discreteTopology_bot _
  let d (i : ℕ) (z : D i) : C i := ⟨z.val, subset_closure (sub i z.property)⟩
  have hd (i : ℕ) : DenseRange (d i) := by
    intro y
    apply closure_subtype.mpr
    refine closure_mono ?_ (dense i y.property)
    intro x hx
    exact ⟨d i ⟨x,hx⟩, mem_range_self _, rfl⟩
  let read (b : ∀ i, ↥(D i)) := fun i => (d i (b i)).val
  have good (b : ∀ i, ↥(D i)) : power E (read b) t := fun i => sub i (b i).property
  obtain ⟨n,k,a,h⟩ := cylinder (fun n => read ⁻¹' G n)
    (fun b => by
      obtain ⟨n,hn⟩ := mem_iUnion.mp (cover _ (good b))
      exact ⟨n,hn⟩)
  exact ⟨n,k,read a,good a,dense_tail d hd a k (G n) h⟩

variable [TopologicalSpace Y] {H : Y → Y → Prop} {f : (ℕ → X) → Y}

/-- Pull back the entire class of f(t). Each component is Gδ, with no
uniform choice of components in the parameter t. -/
theorem class_preimage (s : SigmaThree H) (c : Continuous f) (t : ℕ → X) :
    ∃ G : ℕ → Set (ℕ → X), (∀ n, IsGδ (G n)) ∧
      {z | H (f z) (f t)} = ⋃ n, G n := by
  obtain ⟨V,hV,h⟩ := s (f t)
  refine ⟨fun n => f ⁻¹' V n, fun n => (hV n).preimage c, ?_⟩
  change f ⁻¹' {y | H y (f t)} = _
  rw [h, preimage_iUnion]

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Prefix restoration needs equivalence only at the modified coordinates.
The common tail can consist entirely of boundary points outside the classes. -/
theorem restore (e : Equivalence E) (h : Equivalence H) (hom : Hom (power E) H f)
    {t a : ℕ → X} {k : ℕ} (ha : ∀ i, i < k → E (a i) (t i)) (v : Tail C k)
    (hv : H (f (paste a v)) (f t)) : H (f (paste t v)) (f t) := by
  refine h.trans (hom _ _ ?_) hv
  intro i
  by_cases hi : k ≤ i
  · simp only [paste_tail _ _ hi]
    exact e.refl _
  · simp only [paste_initial _ _ (lt_of_not_ge hi)]
    exact e.symm (ha i (Nat.lt_of_not_ge hi))

/-- The displayed pointwise conclusion, for every actual t. -/
theorem pointwise [PolishSpace X] (e : Equivalence E) (h : Equivalence H)
    (s : SigmaThree H) (c : Continuous f) (hom : Hom (power E) H f) (t : ℕ → X) :
    ∃ k : ℕ, ∀ᶠ v : Tail (fun i => cls E (t i)) k in residual _,
      H (f (paste t v)) (f t) := by
  obtain ⟨G,g,eq⟩ := class_preimage s c t
  have cover (z : ℕ → X) (hz : power E z t) : z ∈ ⋃ n, G n := by
    rw [← eq]
    exact hom _ _ hz
  obtain ⟨n,k,a,ha,hd⟩ := select_section e t G cover
  refine ⟨k, ?_⟩
  have hr := residual_of_dense_Gδ ((g n).preimage (continuous_paste a)) hd
  filter_upwards [hr] with v hv
  apply restore e h hom (a := a) (fun i _ => ha i) v
  change paste a v ∈ {z | H (f z) (f t)}
  rw [eq]
  exact mem_iUnion.mpr ⟨n,hv⟩

end InvariantsUniversality.ThirdPower

#print axioms InvariantsUniversality.ThirdPower.pointwise
