module
public import MixedStratumAssemblyExact
public import SuccessiveRootsDivisibleExact
public import CoordinatePrimaryAssemblyExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators
open Function Set SuccessiveRoots Coordinates
noncomputable section

abbrev sortedTorsionModule (A : Type) [AddCommGroup A] : Submodule ℤ A :=
  (torsionPart A).toIntSubmodule

def actualStratum (A : Type) [AddCommGroup A] : Bool → Type
  | true => torsionPart A
  | false => A ⧸ torsionPart A

scoped instance actualStratum_group {A : Type} [AddCommGroup A] :
    (b : Bool) → AddCommGroup (actualStratum A b)
  | true => (inferInstance : AddCommGroup (torsionPart A))
  | false => (inferInstance : AddCommGroup (A ⧸ torsionPart A))

def actualCut (A : Type) [AddCommGroup A] : Bool → Submodule ℤ A
  | true => sortedTorsionModule A
  | false => ⊤

def restrictStratum (A : Type) [AddCommGroup A] : (b : Bool) → actualCut A b →ₗ[ℤ] actualStratum A b
  | true => (LinearMap.id : torsionPart A →ₗ[ℤ] torsionPart A)
  | false => (QuotientAddGroup.mk' (torsionPart A)).toIntLinearMap.comp (⊤ : Submodule ℤ A).subtype

theorem restrictStratum_surjective (A : Type) [AddCommGroup A] (b : Bool) :
    Surjective (restrictStratum A b) := by
  cases b
  · intro q
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective (torsionPart A) q
    exact ⟨⟨x,Submodule.mem_top⟩,hx⟩
  · exact surjective_id

theorem restrictStratum_kernel (A : Type) [AddCommGroup A] (b : Bool)
    (u : actualCut A b) (hu : restrictStratum A b u = 0) :
    if b then u = 0 else u.val ∈ sortedTorsionModule A := by
  cases b
  · exact (QuotientAddGroup.eq_zero_iff (N:=torsionPart A) _).mp hu
  · exact hu

theorem descends_actual_stratum {I : Type} [Fintype I] [LinearOrder I]
    (A : I → Type) [∀ i, AddCommGroup (A i)] {D : Type} [AddCommGroup D] (J : Finset I)
    (f : MultilinearMap ℤ A D)
    (hv : ∀ L, J ⊂ L → vanishesOn (fun i => sortedTorsionModule (A i)) f L) :
    let b (i : I) := decide (i ∈ J)
    ∃ g : MultilinearMap ℤ (fun i => actualStratum (A i) (b i)) D,
      ∀ x : ∀ i, actualCut (A i) (b i),
        g (fun i => restrictStratum (A i) (b i) (x i)) = f (fun i => (x i).val) := by
  intro b
  let F := f.compLinearMap (fun i => (actualCut (A i) (b i)).subtype)
  apply multilinear_descends_surjections F _ (fun i => restrictStratum_surjective (A i) (b i))
  intro x i hi
  have H := restrictStratum_kernel (A i) (b i) (x i) hi
  by_cases hJ : i ∈ J
  · have h : b i = true := decide_eq_true hJ
    exact F.map_coord_zero i (by simpa only [h,ite_true] using H)
  · have h : b i = false := decide_eq_false hJ
    have hx : (x i).val ∈ sortedTorsionModule (A i) := by
      simpa only [h,Bool.false_eq_true,ite_false] using H
    change f (fun i => (x i).val) = 0
    apply hv (insert i J) (Finset.ssubset_insert hJ)
    intro j hj
    obtain rfl | hj := Finset.mem_insert.mp hj
    · exact hx
    · have h : b j = true := decide_eq_true hj
      have hm : actualCut (A j) (b j) = sortedTorsionModule (A j) := by rw [h]; rfl
      have hp : (x j).val ∈ actualCut (A j) (b j) := (x j).property
      exact (congrArg (fun S : Submodule ℤ (A j) => (x j).val ∈ S) hm).mp hp

theorem actualStratum_torsion (A : Type) [AddCommGroup A] :
    IsTorsionPositive (actualStratum A true) := by
  intro x
  obtain ⟨m,hm,hx⟩ := x.property
  exact ⟨m,hm,Subtype.ext hx⟩

theorem actualStratum_size (A : Type) [AddCommGroup A] (b : Bool) :
    Cardinal.mk (actualStratum A b) ≤ Cardinal.mk A := by
  cases b
  · exact Cardinal.mk_le_of_surjective (QuotientAddGroup.mk'_surjective (torsionPart A))
  · exact Cardinal.mk_subtype_le (torsionPart A : Set A)

theorem actualStratum_free (A : Type) [AddCommGroup A] :
    TorsionFreeByPositive (actualStratum A false) := by
  change TorsionFreeByPositive (A ⧸ torsionPart A)
  intro m hm x y h
  change m • x = m • y at h
  apply sub_eq_zero.mp
  exact quotient_torsionfree m hm _ (by rw [smul_sub,h,sub_self])

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.descends_actual_stratum

