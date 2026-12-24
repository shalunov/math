module
public import SuccessiveRootsExact
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators
open Set Function
noncomputable section

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {A B : I → Type*} {D : Type*}
variable [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [AddCommGroup D]

theorem eq_on_linear_fibers (f : MultilinearMap ℤ A D) (q : ∀ i, A i →ₗ[ℤ] B i)
    (hk : ∀ (x : ∀ i, A i) (i : I), q i (x i) = 0 → f x = 0)
    {x y : ∀ i, A i} (h : ∀ i, q i (x i) = q i (y i)) : f x = f y := by
  apply sub_eq_zero.mp
  have e := f.map_sub_map_piecewise x y Finset.univ
  have p : (Finset.univ : Finset I).piecewise y x = y := by simp
  rw [p] at e
  rw [e]
  apply Finset.sum_eq_zero
  intro i _
  apply hk _ i
  simp [h i]

theorem multilinear_descends_surjections (f : MultilinearMap ℤ A D)
    (q : ∀ i, A i →ₗ[ℤ] B i) (hq : ∀ i, Surjective (q i))
    (hk : ∀ (x : ∀ i, A i) (i : I), q i (x i) = 0 → f x = 0) :
    ∃ g : MultilinearMap ℤ B D, ∀ x, g (fun i => q i (x i)) = f x := by
  let l (i : I) (b : B i) := (hq i b).choose
  have hl (i : I) (b : B i) : q i (l i b) = b := (hq i b).choose_spec
  let G (x : ∀ i, B i) := f (fun i => l i (x i))
  have pull (x : ∀ i, A i) : G (fun i => q i (x i)) = f x :=
    eq_on_linear_fibers f q hk (fun i => hl _ _)
  refine ⟨⟨G,?_,?_⟩,pull⟩
  · intro _ x i a b
    let u (j : I) := l j (x j)
    have liftA (a : B i) (a' : A i) (ha : q i a' = a) :
        G (update x i a) = f (update u i a') := by
      have he : (fun j => q j (update u i a' j)) = update x i a := by
        funext j
        by_cases h : j=i
        · subst j
          simp [ha]
        · simp [update_of_ne h,u,hl]
      exact he ▸ pull (update u i a')
    rw [liftA (a+b) (l i a+l i b) (by simp [hl]),
      liftA a (l i a) (hl _ _),liftA b (l i b) (hl _ _)]
    exact f.map_update_add _ _ _ _
  · intro _ x i c a
    let u (j : I) := l j (x j)
    have liftA (a : B i) (a' : A i) (ha : q i a' = a) :
        G (update x i a) = f (update u i a') := by
      have he : (fun j => q j (update u i a' j)) = update x i a := by
        funext j
        by_cases h : j=i
        · subst j
          simp [ha]
        · simp [update_of_ne h,u,hl]
      exact he ▸ pull (update u i a')
    rw [liftA (c • a) (c • l i a) (by simp [hl]),liftA a (l i a) (hl _ _)]
    exact f.map_update_smul _ _ _ _

def mixedPart (T : ∀ i, Submodule ℤ (A i)) (J : Finset I) (i : I) : Submodule ℤ (A i) :=
  if i ∈ J then T i else ⊤

def mixedKernel (T : ∀ i, Submodule ℤ (A i)) (J : Finset I) (i : I) :
    Submodule ℤ (mixedPart T J i) :=
  if i ∈ J then ⊥ else (T i).comap (mixedPart T J i).subtype

theorem mixed_stratum_descent (T : ∀ i, Submodule ℤ (A i)) (J : Finset I)
    (f : MultilinearMap ℤ A D)
    (hv : ∀ (x : ∀ i, A i) (i : I), i ∉ J →
      (∀ j ∈ insert i J, x j ∈ T j) → f x = 0) :
    ∃ g : MultilinearMap ℤ (fun i => (mixedPart T J i) ⧸ mixedKernel T J i) D,
      ∀ x : ∀ i, mixedPart T J i, g (fun i => (mixedKernel T J i).mkQ (x i)) =
        f (fun i => (x i).val) := by
  let q (i : I) := (mixedKernel T J i).mkQ
  let F := f.compLinearMap (fun i => (mixedPart T J i).subtype)
  apply multilinear_descends_surjections F q (fun i => (mixedKernel T J i).mkQ_surjective)
  intro x i hi
  have hmem : x i ∈ mixedKernel T J i := by
    rw [← Submodule.ker_mkQ (mixedKernel T J i)]
    exact hi
  by_cases hJ : i ∈ J
  · have hx : x i = 0 := by simpa only [mixedKernel,ite_eq_left hJ,Submodule.mem_bot] using hmem
    exact F.map_coord_zero i hx
  · refine hv (fun i => (x i).val) i hJ (fun j hj => ?_)
    rcases Finset.mem_insert.mp hj with e | h
    · subst j
      change (mixedPart T J i).subtype (x i) ∈ T i
      simpa only [mixedKernel,ite_eq_right hJ,Submodule.mem_comap] using hmem
    · have hx := (x j).property
      simpa only [mixedPart,ite_eq_left h] using hx

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.mixed_stratum_descent
