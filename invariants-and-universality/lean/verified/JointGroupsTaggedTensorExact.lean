module
public import Mathlib.Algebra.DirectSum.Basic

@[expose] public section
open scoped DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

variable {I L R D : Type u} [AddCommGroup L] [AddCommGroup R] [AddCommGroup D] [DecidableEq I]

def taggedTensorRight (T : I → L →+ R →+ D) (i : I) (x : L) :
    (⨁ _ : I, R) →+ (⨁ _ : I, D) :=
  DirectSum.toAddMonoid (fun j =>
    if i = j then (DirectSum.of (fun _ : I => D) i).comp (T i x) else 0)

theorem taggedTensorRight_of (T : I → L →+ R →+ D) (i j : I) (x : L) (y : R) :
    taggedTensorRight T i x (DirectSum.of (fun _ : I => R) j y) =
      (if i = j then (DirectSum.of (fun _ : I => D) i).comp (T i x) else 0) y :=
  DirectSum.toAddMonoid_of _ _ _

def taggedTensor (T : I → L →+ R →+ D) :
    (⨁ _ : I, L) →+ (⨁ _ : I, R) →+ (⨁ _ : I, D) :=
  DirectSum.toAddMonoid (fun i => {
    toFun := taggedTensorRight T i
    map_zero' := by
      apply DirectSum.addHom_ext
      intro j y
      rw [taggedTensorRight_of]
      by_cases h : i = j <;> simp [h]
    map_add' := by
      intro x z
      apply DirectSum.addHom_ext
      intro j y
      change taggedTensorRight T i (x+z) (DirectSum.of (fun _ : I => R) j y) =
        taggedTensorRight T i x (DirectSum.of (fun _ : I => R) j y) +
          taggedTensorRight T i z (DirectSum.of (fun _ : I => R) j y)
      rw [taggedTensorRight_of,taggedTensorRight_of,taggedTensorRight_of]
      by_cases h : i = j <;> simp [h] })

theorem taggedTensor_diagonal (T : I → L →+ R →+ D) (i : I) (x : L) (y : R) :
    taggedTensor T (DirectSum.of (fun _ : I => L) i x) (DirectSum.of (fun _ : I => R) i y) =
      DirectSum.of (fun _ : I => D) i (T i x y) := by
  have h : taggedTensor T (DirectSum.of (fun _ : I => L) i x) = taggedTensorRight T i x :=
    DirectSum.toAddMonoid_of _ _ _
  rw [h,taggedTensorRight_of,ite_eq_left rfl]
  rfl

#print axioms taggedTensor_diagonal
end
end IU.Root.Ch17.JointGroups
