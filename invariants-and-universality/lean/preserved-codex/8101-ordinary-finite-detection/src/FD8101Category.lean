import FD8101Reindex
import PosPositive

/-! §8.10.1, lines 1515–1542 and 1623–1632. Transport the checked
category obstruction to the same quotient as the public positive theorem. -/

open Set MeasureTheory
namespace FD.FiniteDetection

variable {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
  {E : ∀ i, Setoid (X i)} (b : CBE E)

theorem tail_iff (h : ℕ) :
    CategoryTail E h ↔ IU8101.exceptions (factors b) ⊆ Iio h := by
  constructor
  · intro er i hi
    exact lt_of_not_ge fun ge => hi fun A ha he =>
      er i ge A ha fun _ _ hr => (he hr).mp
  · intro hs i ge A ha he
    have e : IU8101.Ergodic (factors b i) :=
      Classical.byContradiction fun hi => (not_lt.mpr ge) (hs (a := i) hi)
    exact e A ha fun x y hr => ⟨he x y hr,he y x ((E i).iseqv.symm hr)⟩

theorem exceptions_iff :
    (IU8101.exceptions (factors b)).Finite ↔ ∃ h, CategoryTail E h := by
  constructor
  · intro hf
    obtain ⟨N,hN⟩ := hf.bddAbove
    exact ⟨N+1,(tail_iff b _).mpr fun _ hi => Nat.lt_succ_of_le (hN hi)⟩
  · rintro ⟨h,he⟩
    exact (Set.finite_lt_nat h).subset ((tail_iff b h).mp he)

variable [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, Nonempty (X i)]

/-- Pull back a single joint quotient cylinder with exactly its own head length. -/
theorem cylinder_to_fin {C : Set (Q E univ)} (hc : Cyl (catSmall X) E C) :
    IU8101.Cylinder (factors b) (allClasses b ⁻¹' C) := by
  obtain ⟨n,H,hm,hz,rfl⟩ := hc
  refine ⟨n,headClasses b n ⁻¹' H,?_,?_,?_⟩
  · rw [pull_head]
    exact hm.preimage (headPoints X n).measurable
  · rw [pull_head]
    exact (meagre_homeo _ _).mpr hz
  · ext y
    change proj E n (allClasses b y) ∈ H ↔ _
    rw [commute]
    rfl

/-- Countability is preserved by taking this range, including repeated cylinders. -/
theorem cover_to_fin {S : Set (IU8101.Target (factors b))}
    (hc : Cover (catSmall X) E ((allClasses b).symm ⁻¹' S)) :
    IU8101.Covered (factors b) S := by
  obtain ⟨C,hC,hs⟩ := hc
  refine ⟨range (fun i => allClasses b ⁻¹' C i),countable_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact cylinder_to_fin b (hC i)
  · intro y hy
    have h : allClasses b y ∈ (allClasses b).symm ⁻¹' S :=
      (allClasses b).symm_apply_apply y ▸ hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs h)
    exact mem_sUnion.mpr ⟨_,⟨i,rfl⟩,hi⟩

include b in
theorem category_witness (hn : ¬ ∃ h, CategoryTail E h) :
    ∃ S : Set (Q E univ), MeasurableSet[qBorel E univ] S ∧
      IsMeagre (q E ⁻¹' S) ∧ ¬Cover (catSmall X) E S := by
  have hj : (IU8101.exceptions (factors b)).Infinite :=
    fun hf => hn ((exceptions_iff b).mp hf)
  obtain ⟨T,_,_,hm,hz,_,_,_,_,hno⟩ := IU8101.category_obstruction (factors b) hj
  refine ⟨(allClasses b).symm ⁻¹' T.event,?_,?_,fun hc => hno (cover_to_fin b hc)⟩
  · change MeasurableSet (q E ⁻¹' ((allClasses b).symm ⁻¹' T.event))
    rw [pull_all]
    exact hm.preimage (allPoints X).measurable
  · rw [pull_all]
    exact (meagre_homeo _ _).mpr hz

#print axioms tail_iff
#print axioms exceptions_iff
#print axioms cylinder_to_fin
#print axioms cover_to_fin
#print axioms category_witness
end FD.FiniteDetection
