module
public import RationalWordPaletteExact
public import DivisibleMultilinearExtensionExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators LevelDivision.Code LevelDivision Cardinal
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
noncomputable section

def rationalCodeOnVectors {r : ℕ} {M : Fin r → Type} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℚ (M i)] {D : Type} [AddCommGroup D]
    (f : MultilinearMap ℤ M D) (b : ∀ i, M i) : RationalMultilinearCode D r :=
  (rationalMultilinearCodeEquiv D r).symm
    (f.compLinearMap (fun i => ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (b i)).restrictScalars ℤ))

theorem rationalCodeOnVectors_apply {r : ℕ} {M : Fin r → Type} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℚ (M i)] {D : Type} [AddCommGroup D]
    (f : MultilinearMap ℤ M D) (b : ∀ i, M i) (a : Fin r → ℚ) :
    (rationalCodeOnVectors f b).val a = f (fun i => a i • b i) := rfl

def rationalMapLabels {I H : Type} (l : I → H) : (I →₀ ℚ) →ₗ[ℤ] (H →₀ ℚ) :=
  (Finsupp.lmapDomain ℚ ℚ l).restrictScalars ℤ

theorem rationalMapLabels_single {I H : Type} (l : I → H) (i : I) (q : ℚ) :
    rationalMapLabels l (Finsupp.single i q) = Finsupp.single (l i) q := by
  change Finsupp.mapDomain l (Finsupp.single i q) = _
  exact Finsupp.mapDomain_single

def rationalBasisLabels {I M H : Type} [AddCommGroup M] [Module ℚ M]
    (b : Module.Basis I ℚ M) (l : I → H) : M →ₗ[ℤ] (H →₀ ℚ) :=
  (rationalMapLabels l).comp (b.repr.toLinearMap.restrictScalars ℤ)

theorem rationalBasisLabels_atom {I M H : Type} [AddCommGroup M] [Module ℚ M]
    (b : Module.Basis I ℚ M) (l : I → H) (i : I) (q : ℚ) :
    rationalBasisLabels b l (q • b i) = Finsupp.single (l i) q := by
  change rationalMapLabels l (b.repr (q • b i)) = _
  rw [map_smul,Module.Basis.repr_self,Finsupp.smul_single,smul_eq_mul,mul_one,rationalMapLabels_single]

theorem rationalBasisLabels_read {r : ℕ} {I M H : Fin r → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] {D : Type} [AddCommGroup D]
    (b : ∀ i, Module.Basis (I i) ℚ (M i)) (l : ∀ i, I i → H i)
    (f : MultilinearMap ℤ M D) (T : (∀ i, H i) → RationalMultilinearCode D r)
    (h : ∀ j : (∀ i, I i), T (fun i => l i (j i)) = rationalCodeOnVectors f (fun i => b i (j i))) :
    ∀ x, rationalWordForm T (fun i => rationalBasisLabels (b i) (l i) (x i)) = f x := by
  intro x
  let s (i : Fin r) := ((b i).repr (x i)).support
  let a (i : Fin r) (j : I i) := ((b i).repr (x i)) j • b i j
  have he (i : Fin r) : ∑ j ∈ s i, a i j = x i := by
    simpa only [s,a,Finsupp.linearCombination_apply,Finsupp.sum] using (b i).linearCombination_repr (x i)
  have hsum : (fun i => ∑ j ∈ s i, a i j) = x := funext he
  have hh (i : Fin r) :
      rationalBasisLabels (b i) (l i) (x i) = ∑ j ∈ s i, Finsupp.single (l i j) (((b i).repr (x i)) j) := by
    conv_lhs => rw [← he i]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => rationalBasisLabels_atom _ _ _ _)
  conv_lhs => simp only [hh]
  conv_rhs => rw [← hsum]
  rw [(rationalWordForm T).map_sum_finset, f.map_sum_finset]
  apply Finset.sum_congr rfl
  intro j _
  rw [rationalWordForm_single,h,rationalCodeOnVectors_apply]

theorem rationalWordForm_joint_measurable {r : ℕ} {I : Fin r → Type}
    [∀ i, LinearOrder (I i)] [∀ i, Inhabited (I i)] [∀ i, MeasurableSpace (I i)]
    {D : Type} [AddCommGroup D] [MeasurableSpace D]
    (T : (∀ i, I i)→RationalMultilinearCode D r) (hT : Measurable T)
    (ha : Measurable (fun z : D×D => z.1+z.2)) :
    Measurable (rationalWordForm T : (∀ i, (I i →₀ ℚ)) → D) := by
  have hc : Measurable (fun p : ∀ i, I i →₀ ℚ => fun i => (canonicalCode (p i)).val) :=
    Measurable.of_eval (fun i => (measurable_subtype_coe.comp canonicalCode_measurable).comp
      (measurable_pi_apply i))
  simpa only [Function.comp_def,pack_canonicalCode] using
    (rationalWordForm_raw_measurable T hT ha).comp hc

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.rationalBasisLabels_read
#print axioms InvariantsUniversality.BorelTensors.rationalWordForm_joint_measurable
