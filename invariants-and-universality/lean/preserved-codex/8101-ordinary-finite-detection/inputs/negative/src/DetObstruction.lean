import DetTests
import DetRestrict
import DetFresh
import Mathlib.Order.OrderIsoNat

/-! Finite detection, category necessity, §8.10.1.
The same event is meagre on the whole product and comeagre
after all the selected factors have been restricted. -/

namespace IU8101
open Set
universe u
variable {X : ℕ → Type u} [∀ i, MeasurableSpace (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, BorelSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, Nonempty (X i)]
    {E : ∀ i, CBER (X i)}

omit [∀ i, Nonempty (X i)] in
/-- A comeagre patch of the event would remain comeagre on a
nonempty open refinement where a fresh coordinate forces failure
outside a meagre set. -/
theorem Tests.meagre_hit (T : Tests E) (hj : (exceptions E).Infinite) :
    IsMeagre T.hit := by
  by_contra hn
  obtain ⟨O,ho,hne,hloss⟩ := open_piece T.hit_borel.baireMeasurableSet hn
  obtain ⟨i, hi, hpatch⟩ := fresh_open hj T.V (fun k _ => T.nonemptyV k) ho hne
  have hm : IsMeagre ((Function.eval i : (∀ k, X k) → X i) ⁻¹' (T.A i ∩ T.V i)) :=
    (T.bad i hi).preimage_of_isOpenMap (continuous_apply i) (isOpenMap_eval i)
  apply not_isMeagre_of_isOpen (ho.inter ((T.openV i).preimage (continuous_apply i))) hpatch
  apply (hloss.union hm).mono
  intro x hx
  by_cases h : x ∈ T.hit
  · exact Or.inr ⟨h i hi, hx.2⟩
  · exact Or.inl ⟨h,hx.1⟩

omit [∀ i, BorelSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, Nonempty (X i)] in
/-- Enumerate precisely the nonergodic factors. Every j is required,
including the initial selected coordinates. -/
theorem Tests.hit_iff (T : Tests E) (s : ℕ ≃o exceptions E) (x : ∀ i, X i) :
    q E x ∈ T.event ↔ ∀ j, x (s j).val ∈ T.A (s j).val := by
  change x ∈ q E ⁻¹' T.event ↔ _
  rw [T.pullback]
  refine ⟨fun hx j => hx _ (s j).property, ?_⟩
  intro h i hi
  obtain ⟨j,hj⟩ := s.surjective ⟨i,hi⟩
  have hm := h j
  rw [hj] at hm
  exact hm

/-- The original category obstruction, with both topologies and the same
literal quotient event. No head length or enumeration of cylinders is fixed. -/
theorem category_obstruction (E : ∀ i, CBER (X i)) (hj : (exceptions E).Infinite) :
    ∃ (T : Tests E) (s : ℕ ≃o exceptions E),
      (∀ x, q E x ∈ T.event ↔ ∀ j, x (s j).val ∈ T.A (s j).val) ∧
      MeasurableSet (q E ⁻¹' T.event) ∧ IsMeagre (q E ⁻¹' T.event) ∧
      PolishSpace T.Small ∧ Nonempty T.Small ∧ IsMeagre (T.read ⁻¹' T.event)ᶜ ∧
      (∀ C, Cylinder E C → IsMeagre (T.read ⁻¹' C)) ∧ ¬Covered E T.event := by
  obtain ⟨T⟩ := choose_tests E
  let : Infinite (exceptions E) := hj.to_subtype
  let s := Nat.Subtype.orderIsoOfNat (exceptions E)
  refine ⟨T,s,T.hit_iff s,?_,?_,T.polish_small,T.inhabited_small,T.residual_small,
    fun _ => T.cylinder_small,T.no_cover⟩
  · rw [T.pullback]
    exact T.hit_borel
  · rw [T.pullback]
    exact T.meagre_hit hj

/-- The necessary direction of finite detection under the category reading. -/
theorem finite_exceptions (E : ∀ i, CBER (X i))
    (h : ∀ A : Set (Target E), IsMeagre (q E ⁻¹' A) → Covered E A) :
    (exceptions E).Finite := by
  by_contra hj
  obtain ⟨T,_,_,_,hm,_,_,_,_,hn⟩ := category_obstruction E hj
  exact hn (h T.event hm)

#print axioms Tests.meagre_hit
#print axioms Tests.hit_iff
#print axioms category_obstruction
#print axioms finite_exceptions
end IU8101
