import Pieces1639

/-! Reduction of a dependence to a finite subfamily of active generators. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
variable {D : Type u} [AddCommGroup D] {A : B → AddSubgroup D}
    {S T : Set (B × D)} {x y : D}

theorem finite_span (hx : x ∈ span S p) :
    ∃ F : Finset (B × D), ↑F ⊆ S ∧ x ∈ span (↑F) p := by
  classical
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨b,hb,he⟩ := hx
    exact ⟨{(b,x)},by simpa, basic (by simp) he⟩
  | zero => exact ⟨∅,by simp,(span _ _).zero_mem⟩
  | neg _ _ ih =>
    obtain ⟨F,hF,h⟩ := ih
    exact ⟨F,hF,(span _ _).neg_mem h⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨F,hF,h⟩ := ih
    obtain ⟨G,hG,k⟩ := jh
    refine ⟨F ∪ G,?_,?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hF hG
    rw [Finset.coe_union]
    exact (span _ _).add_mem (move Set.subset_union_left le_rfl h)
      (move Set.subset_union_right le_rfl k)

theorem finite_test (h : ∀ F : Finset (B × D), ↑F ⊆ T → Indep (S ∪ ↑F)) :
    Indep (S ∪ T) := by
  classical
  intro i hi p hp he k hk
  obtain ⟨F,hF,hh⟩ := finite_span hk
  let G := (insert i F).filter (· ∈ T)
  have hG : ↑G ⊆ T := fun _ ha => (Finset.mem_filter.mp ha).2
  have inc : ↑(insert i F : Finset _) ⊆ S ∪ ↑G := by
    intro j hj
    by_cases hv : j ∈ T
    · exact Or.inr (Finset.mem_filter.mpr ⟨hj,hv⟩)
    rcases Finset.mem_insert.mp hj with rfl|ht
    · exact Or.inl (hi.resolve_right hv)
    exact Or.inl ((hF ht).1.resolve_right hv)
  apply h G hG i (inc (Finset.mem_insert_self _ _)) p hp he k
  have hs : (↑F : Set (B × D)) ⊆ (S ∪ ↑G) \ {i} := fun _ hj => ⟨inc (Finset.mem_insert.mpr (Or.inr hj)),(hF hj).2⟩
  exact move hs le_rfl hh

end IU1639.NamedGroup.Middle
