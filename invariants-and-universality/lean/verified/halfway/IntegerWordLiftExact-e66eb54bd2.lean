module
public import IntegerWordTensorExact
public import CoordinateTorsionFreeCompletionExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators
open Function Coordinates LevelDivision
noncomputable section

theorem integerWordTensor_read_lifts {r : ℕ} {I H A : Fin r → Type*}
    [∀ i, AddCommGroup (A i)] {D : Type*} [AddCommGroup D]
    (l : ∀ i, I i → H i) (a : ∀ i, I i → A i) (f : MultilinearMap ℤ A D)
    (T : (∀ i, H i) → D)
    (h : ∀ j : (∀ i, I i), T (fun i => l i (j i)) = f (fun i => a i (j i)))
    (x : ∀ i, I i →₀ ℤ) :
    integerWordTensor T (fun i => Finsupp.mapDomain (l i) (x i)) =
      f (fun i => assemble (a i) (x i)) := by
  let s (i : Fin r) := (x i).support
  have he (i : Fin r) : ∑ j ∈ s i, Finsupp.single j (x i j) = x i :=
    Finsupp.sum_single (x i)
  have hm (i : Fin r) : Finsupp.mapDomain (l i) (x i) =
      ∑ j ∈ s i, Finsupp.single (l i j) (x i j) := by
    conv_lhs => rw [← he i]
    change (Finsupp.mapDomain.addMonoidHom (l i)) _ = _
    simp only [map_sum,Finsupp.mapDomain.addMonoidHom_apply,Finsupp.mapDomain_single]
  have ha (i : Fin r) : assemble (a i) (x i) =
      ∑ j ∈ s i, x i j • a i j := by
    conv_lhs => rw [← he i]
    simp only [map_sum,assemble_single]
  simp only [hm,ha,(integerWordTensor T).map_sum_finset,f.map_sum_finset]
  apply Finset.sum_congr rfl
  intro j _
  rw [integerWordTensor_single,h,f.map_smul_univ]

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.integerWordTensor_read_lifts
