import Mathlib.Topology.Baire.BaireMeasurable

/-! §8.10.1, Source/InvariantChoice.tex, lines 1627–1630.
Restrict the finitely many factors to open subsets and pull the resulting
meagre set back along the open projection of the restricted product. -/

namespace IU8101

universe u
variable {X : ℕ → Type u} [∀ i, TopologicalSpace (X i)]

/-- The prefix projection is continuous, open and onto. Keeping the tail
of any chosen point gives a continuous section through that point. -/
theorem restricted_prefix (U : ∀ i, Set (X i)) (hne : ∀ i, (U i).Nonempty) (n : ℕ) :
    IsOpenQuotientMap (fun x : ∀ i, ↥(U i) => fun i : Fin n => x i.val) := by
  let proj (x : ∀ i, ↥(U i)) (i : Fin n) := x i.val
  let fill (x : ∀ i, ↥(U i)) (y : ∀ i : Fin n, ↥(U i.val)) (k : ℕ) : ↥(U k) :=
    if h : k < n then y ⟨k, h⟩ else x k
  have right (x : ∀ i, ↥(U i)) : Function.RightInverse (fill x) proj := by
    intro y
    funext i
    simp [proj, fill, i.isLt]
  let x₀ : ∀ i, ↥(U i) := fun i => ⟨(hne i).choose, (hne i).choose_spec⟩
  refine ⟨(right x₀).surjective, continuous_pi (fun i => continuous_apply i.val), ?_⟩
  apply IsOpenMap.of_sections
  intro x
  have hc : Continuous (fill x) := by
    apply continuous_pi
    intro k
    by_cases h : k < n
    · simp only [fill, dite_eq_left h]
      exact continuous_apply (A := fun i : Fin n => ↥(U i.val)) ⟨k, h⟩
    · simp only [fill, dite_eq_right h]
      exact continuous_const
  refine ⟨fill x, hc.continuousAt, ?_, right x⟩
  funext k
  by_cases h : k < n <;> simp [fill, h]

/-- The inclusion of the restricted finite product into the full prefix
is open because the index type is finite. -/
theorem prefix_inclusion (U : ∀ i, Set (X i)) (ho : ∀ i, IsOpen (U i)) (n : ℕ) :
    Continuous (fun y : ∀ i : Fin n, ↥(U i.val) => fun i => (y i).val) ∧
    IsOpenMap (fun y : ∀ i : Fin n, ↥(U i.val) => fun i => (y i).val) := by
  let v (i : Fin n) : ↥(U i.val) → X i.val := Subtype.val
  exact ⟨Continuous.piMap (f := v) (fun _ => continuous_subtype_val),
    IsOpenMap.piMap (f := v) (fun i => (ho i.val).isOpenMap_subtype_val)
      (Filter.eventually_cofinite.mpr (Set.toFinite _))⟩

theorem meagre_prefix (U : ∀ i, Set (X i)) (ho : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty) (n : ℕ) (s : Set (∀ i : Fin n, X i.val)) (hm : IsMeagre s) :
    IsMeagre ((fun x : ∀ i, ↥(U i) => fun i : Fin n => (x i.val).val) ⁻¹' s) := by
  obtain ⟨hc, hop⟩ := prefix_inclusion U ho n
  have h := restricted_prefix U hne n
  exact (hm.preimage_of_isOpenMap hc hop).preimage_of_isOpenMap h.continuous h.isOpenMap

end IU8101

#print axioms IU8101.restricted_prefix
#print axioms IU8101.prefix_inclusion
#print axioms IU8101.meagre_prefix
