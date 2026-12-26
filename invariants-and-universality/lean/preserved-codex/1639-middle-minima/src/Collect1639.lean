import ModCenter1639

/-! Collection of a word modulo a central subgroup. Each generator can be moved to the end with its entire integer exponent. -/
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

variable {G I : Type u} [Group G] {Z : Subgroup G} {g : I → G} {F E : Set I} {x : G}

def words (Z : Subgroup G) (g : I → G) (F : Set I) :=
  Subgroup.closure ((Z : Set G) ∪ g '' F)

theorem word_mono (he : E ⊆ F) : words Z g E ≤ words Z g F :=
  Subgroup.closure_mono (Set.union_subset_union_right _ (Set.image_mono he))

theorem word_z (hx : x ∈ Z) : x ∈ words Z g F := Subgroup.subset_closure (Or.inl hx)
theorem word_g {i : I} (hi : i ∈ F) : g i ∈ words Z g F :=
  Subgroup.subset_closure (Or.inr ⟨i,hi,rfl⟩)

theorem finite_word (hx : x ∈ words Z g F) :
    ∃ E : Set I, E.Finite ∧ E ⊆ F ∧ x ∈ words Z g E := by
  induction hx using Subgroup.closure_induction with
  | mem x h =>
    rcases h with hz|⟨i,hi,rfl⟩
    · exact ⟨∅,Set.finite_empty,Set.empty_subset _,word_z hz⟩
    exact ⟨{i},Set.finite_singleton _,Set.singleton_subset_iff.mpr hi,word_g rfl⟩
  | one => exact ⟨∅,Set.finite_empty,Set.empty_subset _,(words _ _ _).one_mem⟩
  | mul _ _ _ _ h k =>
    obtain ⟨E,he,hs,hx⟩ := h
    obtain ⟨W,hw,ht,hy⟩ := k
    exact ⟨E ∪ W,he.union hw,Set.union_subset hs ht,
      (words _ _ _).mul_mem (word_mono Set.subset_union_left hx)
        (word_mono Set.subset_union_right hy)⟩
  | inv _ _ h =>
    obtain ⟨E,he,hs,hx⟩ := h
    exact ⟨E,he,hs,(words _ _ _).inv_mem hx⟩

theorem collect (hc : ClassTwo G) (hz : Z ≤ Subgroup.center G)
    (hg : ∀ i j, ⁅g i,g j⁆ ∈ Z) {i : I} (hx : x ∈ words Z g (insert i F)) :
    ∃ y ∈ words Z g F, ∃ k : ℤ, x = y * g i ^ k := by
  have comm : words Z g F ≤ Z.comap (rightComm hc (g i)) := by
    apply (Subgroup.closure_le _).mpr
    rintro z (h|⟨j,_,rfl⟩)
    · change ⁅g i,z⁆ ∈ Z
      rw [commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hz h) _)]
      exact Z.one_mem
    exact hg i j
  have swap (a) (ha : a ∈ words Z g F) (k : ℤ) :
      ∃ b ∈ words Z g F, g i ^ k * a = b * g i ^ k := by
    have hv : ⁅g i ^ k,a⁆ ∈ Z := by
      rw [show ⁅g i ^ k,a⁆ = ⁅g i,a⁆ ^ k from map_zpow (leftComm hc a) (g i) k]
      exact Z.zpow_mem (comm ha) k
    exact ⟨_,(words Z g F).mul_mem (word_z hv) ha,by
      rw [commutatorElement_def,inv_mul_cancel_right,inv_mul_cancel_right]⟩
  induction hx using Subgroup.closure_induction with
  | mem a h =>
    rcases h with ha|⟨j,(rfl|hj),rfl⟩
    · exact ⟨_,word_z ha,0,by rw [zpow_zero,mul_one]⟩
    · exact ⟨1,(words _ _ _).one_mem,1,by rw [zpow_one,one_mul]⟩
    exact ⟨_,word_g hj,0,by rw [zpow_zero,mul_one]⟩
  | one => exact ⟨1,(words _ _ _).one_mem,0,by rw [zpow_zero,mul_one]⟩
  | mul _ _ _ _ h k =>
    obtain ⟨a,ha,m,rfl⟩ := h
    obtain ⟨b,hb,n,rfl⟩ := k
    obtain ⟨c,hc',he⟩ := swap _ hb m
    exact ⟨_,(words _ _ _).mul_mem ha hc',m+n,by
      rw [zpow_add,mul_assoc,← mul_assoc (g i ^ m),he,mul_assoc,mul_assoc]⟩
  | inv _ _ h =>
    obtain ⟨a,ha,m,rfl⟩ := h
    obtain ⟨b,hb,he⟩ := swap _ ((words _ _ _).inv_mem ha) (-m)
    exact ⟨b,hb,-m,by rw [mul_inv_rev,← zpow_neg,he]⟩

end IU1639.NamedGroup.Middle
