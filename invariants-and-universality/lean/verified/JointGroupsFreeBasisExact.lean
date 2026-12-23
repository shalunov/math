module
public import JointGroupsFreePivotsExact

@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

variable {I : Type u} [LinearOrder I] (H : AddSubgroup (I →₀ ℤ))

theorem freeLatticeMap_eval_leading (v : FreePivotIndex H →₀ ℤ) (i : FreePivotIndex H)
    (hi : ∀ j ∈ v.support, j.val ≤ i.val) :
    (freeLatticeMap H v).val i.val = (v i) * (freeLatticeGenerator H i.val).val := by
  classical
  have E : freeLatticeMap H v =
      v.sum (fun (j : FreePivotIndex H) k => k • (freeLatticePivot H j.val).val) := rfl
  rw [E]
  let t : H →+ ℤ :=
    { toFun x := x.val i.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change t (v.sum _) = _
  rw [Finsupp.sum,map_sum,Finset.sum_eq_single i]
  · change (v i) • (freeLatticePivot H i.val).val.val i.val = _
    rw [freeLatticePivot_coord,zsmul_eq_mul]
    rfl
  · intro j hj hne
    change (v j) • (freeLatticePivot H j.val).val.val i.val = 0
    rw [freeLatticePivot_above H _ _
      (lt_of_le_of_ne (hi j hj) (fun h => hne (Subtype.ext h))),smul_zero]
  · intro hic
    rw [Finsupp.notMem_support_iff.mp hic]
    simp

theorem freeLatticeMap_injective : Function.Injective (freeLatticeMap H) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have hn' : v.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hn (Finsupp.support_eq_empty.mp h))
  let i := v.support.max' hn'
  have hi : i ∈ v.support := Finset.max'_mem _ _
  have hle : ∀ j ∈ v.support, j.val ≤ i.val := fun j hj =>
    Finset.le_max' _ _ hj
  have h := freeLatticeMap_eval_leading H v i hle
  rw [hv] at h
  have hm : (v i) * (freeLatticeGenerator H i.val).val = 0 := h.symm
  have hz := (mul_eq_zero.mp hm).resolve_right i.property
  exact (Finsupp.mem_support_iff.mp hi) hz

theorem freeLatticeMap_surjective [WellFoundedLT I] : Function.Surjective (freeLatticeMap H) := by
  classical
  have below (j : I) (x : H) (hn : x.val.support.Nonempty) (hj : x.val.support.max' hn = j) :
      ∃ z, freeLatticeMap H z = x := by
    induction j using WellFoundedLT.induction generalizing x with
    | ind j ih =>
      have hjS : j ∈ x.val.support := hj ▸ Finset.max'_mem _ _
      have hxj : x.val j ≠ 0 := Finsupp.mem_support_iff.mp hjS
      have hcut : x ∈ freeLatticeCut H j := by
        intro k hk
        apply Finsupp.notMem_support_iff.mp
        intro hm
        exact (not_le_of_gt hk) (hj ▸ Finset.le_max' _ _ hm)
      obtain ⟨a,ha⟩ := freeLatticePivot_multiple H (⟨x,hcut⟩ : freeLatticeCut H j)
      have hp : (freeLatticeGenerator H j).val ≠ 0 := by
        intro hp₀
        rw [freeLatticePivot_coord,hp₀,smul_zero] at ha
        exact hxj ha
      let i : FreePivotIndex H := ⟨j,hp⟩
      let r := x - a • (freeLatticePivot H j).val
      have hr (k : I) (hjk : j ≤ k) : r.val k = 0 := by
        change x.val k - a • (freeLatticePivot H j).val.val k = 0
        rcases eq_or_lt_of_le hjk with rfl | hk
        · exact sub_eq_zero.mpr ha
        · rw [hcut k hk,freeLatticePivot_above H _ _ hk,smul_zero,sub_zero]
      obtain ⟨w,hw⟩ : ∃ w, freeLatticeMap H w = r := by
        by_cases hr₀ : r = 0
        · exact ⟨0,by rw [map_zero,hr₀]⟩
        · have hrn : r.val.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
            (fun h => hr₀ (Subtype.ext (Finsupp.support_eq_empty.mp h)))
          let k := r.val.support.max' hrn
          have hk : k < j := lt_of_not_ge (fun h => (Finsupp.mem_support_iff.mp
            (Finset.max'_mem _ hrn)) (hr k h))
          exact ih k hk r hrn rfl
      refine ⟨w + Finsupp.single i a,?_⟩
      rw [map_add,hw,freeLatticeMap_single]
      exact sub_add_cancel _ _
  intro x
  by_cases hx : x = 0
  · exact ⟨0,by rw [map_zero,hx]⟩
  · have hn : x.val.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun h => hx (Subtype.ext (Finsupp.support_eq_empty.mp h)))
    exact below _ x hn rfl

def freeSubgroupOfIntegralFinsupp [WellFoundedLT I] : (FreePivotIndex H →₀ ℤ) ≃+ H :=
  AddEquiv.ofBijective (freeLatticeMap H) ⟨freeLatticeMap_injective H,freeLatticeMap_surjective H⟩

#print axioms freeSubgroupOfIntegralFinsupp
end
end IU.Root.Ch17.JointGroups
