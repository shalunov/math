import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Basic

/- Adapted to arbitrary PID from JointGroupsFreePivotsExact and
   JointGroupsFreeBasisExact (shalunov/math, 6fcbf322). -/
namespace PIDVariant
noncomputable section
universe u
variable {R : Type u} [CommRing R] [IsPrincipalIdealRing R]
variable {I : Type u} [LinearOrder I] (H : Submodule R (I →₀ R))

def freeLatticeCut (i : I) : Submodule R H where
  carrier := {x | ∀ j, i < j → x.val j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy j hj => by
    change x.val j + y.val j = 0
    rw [hx j hj,hy j hj,add_zero]
  smul_mem' := fun c {x} hx j hj => by
    change c • x.val j = 0
    rw [hx j hj,smul_zero]

def freeLatticeCoeff (i : I) : freeLatticeCut H i →ₗ[R] R where
  toFun x := x.val.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def freeLatticeGenerator (i : I) : (freeLatticeCoeff H i).range :=
  ⟨Submodule.IsPrincipal.generator _, Submodule.IsPrincipal.generator_mem _⟩

theorem freeLatticeGenerator_spans (i : I) (k : (freeLatticeCoeff H i).range) :
    ∃ m : R, m • (freeLatticeGenerator H i).val = k.val :=
  (Submodule.IsPrincipal.mem_iff_eq_smul_generator _).mp k.property |>.imp fun _ h => h.symm

def freeLatticePivot (i : I) : freeLatticeCut H i :=
  (freeLatticeGenerator H i).property.choose

theorem freeLatticePivot_coord (i : I) :
    (freeLatticePivot H i).val.val i = (freeLatticeGenerator H i).val :=
  (freeLatticeGenerator H i).property.choose_spec

theorem freeLatticePivot_above (i j : I) (h : i < j) :
    (freeLatticePivot H i).val.val j = 0 := (freeLatticePivot H i).property j h

theorem freeLatticePivot_multiple {i : I} (x : freeLatticeCut H i) :
    ∃ k : R, x.val.val i = k • (freeLatticePivot H i).val.val i := by
  obtain ⟨k,hk⟩ := freeLatticeGenerator_spans H i ((freeLatticeCoeff H i).rangeRestrict x)
  exact ⟨k,by rw [freeLatticePivot_coord]; exact hk.symm⟩

abbrev FreePivotIndex := {i : I // (freeLatticeGenerator H i).val ≠ 0}

def freeLatticeMap : (FreePivotIndex H →₀ R) →ₗ[R] H :=
  Finsupp.linearCombination R (fun i : FreePivotIndex H => (freeLatticePivot H i.val).val)

theorem freeLatticeMap_single (i : FreePivotIndex H) (k : R) :
    freeLatticeMap H (Finsupp.single i k) = k • (freeLatticePivot H i.val).val :=
  Finsupp.linearCombination_single _ _ _

theorem freeLatticeMap_eval_leading (v : FreePivotIndex H →₀ R) (i : FreePivotIndex H)
    (hi : ∀ j ∈ v.support, j.val ≤ i.val) :
    (freeLatticeMap H v).val i.val = (v i) * (freeLatticeGenerator H i.val).val := by
  classical
  have E : freeLatticeMap H v =
      v.sum (fun (j : FreePivotIndex H) k => k • (freeLatticePivot H j.val).val) := rfl
  rw [E]
  let t : H →+ R :=
    { toFun x := x.val i.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change t (v.sum _) = _
  rw [Finsupp.sum,map_sum,Finset.sum_eq_single i]
  · change (v i) • (freeLatticePivot H i.val).val.val i.val = _
    rw [freeLatticePivot_coord,smul_eq_mul]
  · intro j hj hne
    change (v j) • (freeLatticePivot H j.val).val.val i.val = 0
    rw [freeLatticePivot_above H _ _
      (lt_of_le_of_ne (hi j hj) (fun h => hne (Subtype.ext h))),smul_zero]
  · intro hic
    rw [Finsupp.notMem_support_iff.mp hic]
    simp

variable [IsDomain R]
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

omit [IsDomain R] in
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
      exact sub_add_cancel x (a • (freeLatticePivot H j).val)
  intro x
  by_cases hx : x = 0
  · exact ⟨0,by rw [map_zero,hx]⟩
  · have hn : x.val.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun h => hx (Subtype.ext (Finsupp.support_eq_empty.mp h)))
    exact below _ x hn rfl

def freeSubmoduleOfFinsupp [WellFoundedLT I] : (FreePivotIndex H →₀ R) ≃ₗ[R] H :=
  LinearEquiv.ofBijective (freeLatticeMap H) ⟨freeLatticeMap_injective H,freeLatticeMap_surjective H⟩

#print axioms freeSubmoduleOfFinsupp
end
end PIDVariant
