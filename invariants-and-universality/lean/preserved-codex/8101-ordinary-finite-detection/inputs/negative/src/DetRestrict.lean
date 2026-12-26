import DetData
import DetPrefix

/-! §8.10.1, lines 1627–1631. Work inside the actual countable
product of the chosen nonempty open sets. -/

namespace IU8101.Tests
open Set
universe u
variable {X : ℕ → Type u} [∀ i, MeasurableSpace (X i)] [∀ i, TopologicalSpace (X i)]
  {E : ∀ i, CBER (X i)} (T : Tests E)

abbrev Small := ∀ i, ↥(T.U i)

def includePoint (x : T.Small) : ∀ i, X i := fun i => (x i).val

def read (x : T.Small) : Target E := q E (T.includePoint x)

theorem polish_small [∀ i, PolishSpace (X i)] : PolishSpace T.Small := by
  let : ∀ i, PolishSpace ↥(T.U i) := fun i => (T.openU i).polishSpace
  unfold Small
  infer_instance

theorem inhabited_small : Nonempty T.Small :=
  ⟨fun i => ⟨(T.nonemptyU i).choose, (T.nonemptyU i).choose_spec⟩⟩

/-- Each failure is pulled back through a continuous open coordinate map. -/
theorem residual_small : IsMeagre (T.read ⁻¹' T.event)ᶜ := by
  let loss (i : ℕ) := (fun x : T.Small => (x i).val) ⁻¹' ((T.A i)ᶜ ∩ T.U i)
  have hm (i : ℕ) : IsMeagre (loss i) := by
    have hi : IsMeagre ((Subtype.val : ↥(T.U i) → X i) ⁻¹' ((T.A i)ᶜ ∩ T.U i)) :=
      (T.good i).preimage_of_isOpenMap continuous_subtype_val (T.openU i).isOpenMap_subtype_val
    exact hi.preimage_of_isOpenMap (f := (Function.eval i : T.Small → ↥(T.U i)))
      (continuous_apply i) (isOpenMap_eval i)
  apply (isMeagre_iUnion hm).mono
  intro x hx
  by_contra h
  apply hx
  change T.includePoint x ∈ q E ⁻¹' T.event
  rw [T.pullback]
  intro i _
  by_contra hi
  exact h (mem_iUnion.mpr ⟨i, hi, (x i).property⟩)

/-- Restrict each original quotient cylinder by its own finite prefix length. -/
theorem cylinder_small {C : Set (Target E)} (hc : Cylinder E C) :
    IsMeagre (T.read ⁻¹' C) := by
  obtain ⟨n,D,_,hm,rfl⟩ := hc
  exact meagre_prefix T.U T.openU T.nonemptyU n (qHead E n ⁻¹' D) hm

/-- A representative witnessing pointwise failure for each proposed countable cover. -/
theorem escape [∀ i, PolishSpace (X i)] (c : Set (Set (Target E))) (hc : c.Countable)
    (hcyl : ∀ C ∈ c, Cylinder E C) :
    ∃ x : T.Small, T.read x ∈ T.event ∧ ∀ C ∈ c, T.read x ∉ C := by
  let := T.polish_small
  let := T.inhabited_small
  let : Countable c := hc.to_subtype
  have hm : IsMeagre (⋃ C : c, T.read ⁻¹' C.val) :=
    isMeagre_iUnion fun C => T.cylinder_small (hcyl C.val C.property)
  by_contra h
  apply not_isMeagre_of_isOpen (isOpen_univ (X := T.Small)) univ_nonempty
  apply (T.residual_small.union hm).mono
  intro x _
  by_cases hx : T.read x ∈ T.event
  · right
    by_contra ho
    exact h ⟨x,hx,fun C hC hxC => ho (mem_iUnion.mpr ⟨⟨C,hC⟩,hxC⟩)⟩
  · exact Or.inl hx

theorem no_cover [∀ i, PolishSpace (X i)] : ¬Covered E T.event := by
  rintro ⟨c,hc,hcyl,hsub⟩
  obtain ⟨x,hx,havoid⟩ := T.escape c hc hcyl
  obtain ⟨C,hC,hmem⟩ := mem_sUnion.mp (hsub hx)
  exact havoid C hC hmem

#print axioms polish_small
#print axioms inhabited_small
#print axioms residual_small
#print axioms cylinder_small
#print axioms escape
#print axioms no_cover
end IU8101.Tests
