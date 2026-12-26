import Mathlib.Topology.MetricSpace.Polish

namespace IU8101

universe u

/-- A basic open box leaves a coordinate in the infinite set `J` unrestricted. -/
theorem fresh_open {X : ℕ → Type u} [∀ i, TopologicalSpace (X i)]
    {J : Set ℕ} (hj : J.Infinite) (V : ∀ i, Set (X i))
    (hv : ∀ i ∈ J, (V i).Nonempty) {O : Set (∀ i, X i)}
    (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ i ∈ J, (O ∩ (Function.eval i ⁻¹' V i)).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨I, U, hU, hbox⟩ := isOpen_pi_iff.mp ho x hx
  obtain ⟨i, hi, hiI⟩ := hj.exists_notMem_finset I
  obtain ⟨y, hy⟩ := hv i hi
  refine ⟨i, hi, Function.update x i y, hbox ?_, ?_⟩
  · intro j hjI
    have hji : j ≠ i := fun e => hiI (e ▸ hjI)
    rw [Function.update_of_ne hji]
    exact (hU j hjI).2
  · change Function.update x i y i ∈ V i
    rw [Function.update_self]
    exact hy

#print axioms fresh_open
end IU8101
