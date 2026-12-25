import IU1853DirectSums

open Set Function MeasureTheory

namespace InvariantsUniversality.Return.CountableSeparation

universe u

def finiteIdeal (N : Type u) : PrintedIdeal N where
  carrier := {A | A.Finite}
  finite_mem := by intro A h; exact h
  subset_mem := by intro A B h hB; exact Set.Finite.subset hB h
  union_mem := by intro A B hA hB; exact Set.Finite.union hA hB

theorem polar_finiteIdeal_carrier (N : Type u) :
    (polar (finiteIdeal N)).carrier = univ := by
  apply Set.eq_univ_of_forall
  intro B A hA
  exact Set.Finite.subset hA inter_subset_left

theorem finiteIdeal_isFrechet (N : Type u) : IsFrechet (finiteIdeal N) := by
  apply Set.Subset.antisymm
  · intro A hA B _
    exact Set.Finite.subset hA inter_subset_right
  · intro A hA
    have h : (univ : Set N) ∈ (polar (finiteIdeal N)).carrier := by
      rw [polar_finiteIdeal_carrier]
      exact mem_univ _
    have hf := hA univ h
    rwa [univ_inter] at hf

theorem measurableSet_finiteIdeal (N : Type u) [Countable N] :
    MeasurableSet (analyticIdealCodes (finiteIdeal N)) := by
  classical
  have e : analyticIdealCodes (finiteIdeal N) =
      ⋃ F : Finset N, {a | bitSubset a ⊆ (F : Set N)} := by
    ext a
    constructor
    · intro h
      change (bitSubset a).Finite at h
      exact mem_iUnion.2 ⟨h.toFinset,fun _ hx => h.mem_toFinset.2 hx⟩
    · intro h
      obtain ⟨F,hF⟩ := mem_iUnion.1 h
      exact F.finite_toSet.subset hF
  rw [e]
  exact MeasurableSet.iUnion fun F => (isClosed_bitSubset_subset (F : Set N)).measurableSet

theorem measurableSet_polar_finiteIdeal (N : Type u) :
    MeasurableSet (analyticIdealCodes (polar (finiteIdeal N))) := by
  have e : analyticIdealCodes (polar (finiteIdeal N)) = univ := by
    apply Set.eq_univ_of_forall
    intro a
    change bitSubset a ∈ (polar (finiteIdeal N)).carrier
    rw [polar_finiteIdeal_carrier]
    exact mem_univ _
  rw [e]
  exact MeasurableSet.univ

/-- Reading the polar along the same bijection preserves the original
finite-intersection test in both directions. -/
theorem polar_mem_iff_of_equiv {M N : Type u} {I : PrintedIdeal M} {J : PrintedIdeal N}
    (e : M ≃ N) (h : ∀ A, A ∈ J.carrier ↔ e ⁻¹' A ∈ I.carrier) (B : Set N) :
    B ∈ (polar J).carrier ↔ e ⁻¹' B ∈ (polar I).carrier := by
  constructor
  · intro hB A hA
    have hJ : e '' A ∈ J.carrier := (h _).2 (by rwa [preimage_image_eq _ e.injective])
    have hf := (hB _ hJ).preimage e.injective.injOn
    rwa [preimage_inter,preimage_image_eq _ e.injective] at hf
  · intro hB A hA
    apply Set.Finite.of_preimage (f := e) _ e.surjective
    exact hB _ ((h A).1 hA)

theorem isFrechet_of_equiv {M N : Type u} {I : PrintedIdeal M} {J : PrintedIdeal N}
    (e : M ≃ N) (h : ∀ A, A ∈ J.carrier ↔ e ⁻¹' A ∈ I.carrier) (hI : IsFrechet I) :
    IsFrechet J := by
  change J.carrier = (polar (polar J)).carrier
  ext A
  rw [h A,polar_mem_iff_of_equiv e (polar_mem_iff_of_equiv e h),polar_polar_carrier hI]

theorem measurableSet_codes_of_equiv {M N : Type u} [Countable M] [Countable N]
    {I : PrintedIdeal M} {J : PrintedIdeal N}
    (e : M ≃ N) (h : ∀ A, A ∈ J.carrier ↔ e ⁻¹' A ∈ I.carrier)
    (hI : MeasurableSet (analyticIdealCodes I)) : MeasurableSet (analyticIdealCodes J) := by
  let read (a : N → Bool) := a ∘ e
  have hc : Continuous read :=
    continuous_pi fun i => continuous_apply (A := fun _ : N => Bool) (e i)
  have he : analyticIdealCodes J = read ⁻¹' analyticIdealCodes I := by
    ext a
    exact h (bitSubset a)
  rw [he]
  exact hI.preimage hc.measurable

/-- The least class on countably infinite carriers containing Fin
and closed under isomorphism, orthogonals and nonempty countable
direct sums. Finite nonempty index sets are included. Using the
tagged union identifies the pieces of an arbitrary partition via
the bijection from the tagged union to the original carrier. -/
inductive GeneratedClass : {N : Type u} → PrintedIdeal N → Prop where
  | fin (N : Type u) [Countable N] [Infinite N] : GeneratedClass (finiteIdeal N)
  | iso {M N : Type u} [Countable M] [Countable N] {I : PrintedIdeal M} {J : PrintedIdeal N}
      (e : M ≃ N) (read : ∀ A, A ∈ J.carrier ↔ e ⁻¹' A ∈ I.carrier)
      (h : GeneratedClass I) : GeneratedClass J
  | perp {N : Type u} {I : PrintedIdeal N} (h : GeneratedClass I) :
      GeneratedClass (polar I)
  | sum {ι : Type} [Countable ι] [Nonempty ι] {N : ι → Type u}
      [∀ i, Countable (N i)] (J : ∀ i, PrintedIdeal (N i)) (h : ∀ i, GeneratedClass (J i)) :
      GeneratedClass (idealSum J)

/-- The induction keeps both Borel structures and double orthogonality
together, so the orthogonal step exchanges exactly the two sides. -/
theorem generated_isFrechet_both_borel {N : Type u} {I : PrintedIdeal N}
    (h : GeneratedClass I) : IsFrechet I ∧ MeasurableSet (analyticIdealCodes I) ∧
      MeasurableSet (analyticIdealCodes (polar I)) := by
  induction h with
  | fin N => exact ⟨finiteIdeal_isFrechet N,measurableSet_finiteIdeal N,
      measurableSet_polar_finiteIdeal N⟩
  | iso e read _ ih =>
    exact ⟨isFrechet_of_equiv e read ih.1,measurableSet_codes_of_equiv e read ih.2.1,
      measurableSet_codes_of_equiv e (polar_mem_iff_of_equiv e read) ih.2.2⟩
  | @perp N J _ ih =>
    refine ⟨polar_isFrechet J,ih.2.2,?_⟩
    have e : analyticIdealCodes (polar (polar J)) = analyticIdealCodes J := by
      unfold analyticIdealCodes
      rw [polar_polar_carrier ih.1]
    rw [e]
    exact ih.2.1
  | sum J _ ih =>
    exact ⟨idealSum_isFrechet (fun i => (ih i).1),measurableSet_idealSum (fun i => (ih i).2.1),
      measurableSet_polar_idealSum (fun i => (ih i).2.2)⟩

/-- Theorem 18.5.3, (3) implies (1), for the original ideal and its polar. -/
theorem generated_implies_both_analytic {N : Type u} [Countable N] [Infinite N]
    {I : PrintedIdeal N} (h : GeneratedClass I) :
    AnalyticSet (analyticIdealCodes I) ∧ AnalyticSet (analyticIdealCodes (polar I)) := by
  let _ : PolishSpace (N → Bool) := by constructor
  obtain ⟨_,hI,hP⟩ := generated_isFrechet_both_borel h
  exact ⟨hI.analyticSet,hP.analyticSet⟩

#print axioms polar_finiteIdeal_carrier
#print axioms polar_mem_iff_of_equiv
#print axioms generated_isFrechet_both_borel
#print axioms generated_implies_both_analytic

end InvariantsUniversality.Return.CountableSeparation
