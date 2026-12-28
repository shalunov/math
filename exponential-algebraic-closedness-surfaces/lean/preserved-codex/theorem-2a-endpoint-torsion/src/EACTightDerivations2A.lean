module
public import EACTightSampleFields2A
public import Transfer11

/-!
# Theorem 2A. Derivations on samples

The sample derivation is pointwise. It kills all sampled algebraic
numbers. The image of a fixed complex number differentiates to the
image of its derivative.
-/
@[expose] public section
noncomputable section
open Filter Set
namespace EAC.Theorem2A

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {ι : Type} {U : Ultrafilter ι}

theorem kill_algebraic [CharZero F] (D : Derivation F K K)
    {x : K} (hx : IsAlgebraic F x) : D x = 0 := by
  have he := D.map_aeval (minpoly F x) x
  rw [minpoly.aeval,map_zero,smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))

def onSample (U : Ultrafilter ι) (D : Derivation ℚ ℂ ℂ) : Ultra U → Ultra U :=
  Germ.map D

theorem onSample_apply (D : Derivation ℚ ℂ ℂ) (f : ι → ℂ) :
    onSample U D (sample U f) = sample U (fun i => D (f i)) := rfl

theorem onSample_zero (D : Derivation ℚ ℂ ℂ) {a : Ultra U} (ha : a ∈ algSamples U) :
    onSample U D a = 0 := by
  obtain ⟨f,rfl⟩ := sample_surjective U a
  rw [onSample_apply,sample_zero]
  exact (algSamples_mem.mp ha).mono fun _ h => kill_algebraic D h

theorem onSample_add (D : Derivation ℚ ℂ ℂ) (x y : Ultra U) :
    onSample U D (x+y) = onSample U D x + onSample U D y := by
  obtain ⟨f,rfl⟩ := sample_surjective U x
  obtain ⟨g,rfl⟩ := sample_surjective U y
  rw [← map_add,onSample_apply,onSample_apply,onSample_apply,← map_add,sample_eq]
  exact Eventually.of_forall fun _ => map_add D _ _

theorem onSample_mul (D : Derivation ℚ ℂ ℂ) (x y : Ultra U) :
    onSample U D (x*y) = x * onSample U D y + y * onSample U D x := by
  obtain ⟨f,rfl⟩ := sample_surjective U x
  obtain ⟨g,rfl⟩ := sample_surjective U y
  rw [← map_mul,onSample_apply,onSample_apply,onSample_apply,← map_mul,← map_mul,
    ← map_add,sample_eq]
  exact Eventually.of_forall fun i => D.leibniz (f i) (g i)

def liftDeriv (U : Ultrafilter ι) (D : Derivation ℚ ℂ ℂ) :
    Derivation (algSamples U) (Ultra U) (Ultra U) :=
  Derivation.mk' {
    toFun := onSample U D
    map_add' := onSample_add D
    map_smul' := by
      intro a z
      change onSample U D (a.val * z) = a.val * onSample U D z
      rw [onSample_mul,onSample_zero D a.property,mul_zero,add_zero] }
    (fun x y => onSample_mul D x y)

theorem liftDeriv_sample (D : Derivation ℚ ℂ ℂ) (f : ι → ℂ) :
    liftDeriv U D (sample U f) = sample U (fun i => D (f i)) := rfl

theorem liftDeriv_constant (D : Derivation ℚ ℂ ℂ) (c : ℂ) :
    liftDeriv U D (algebraMap ℂ (Ultra U) c) = algebraMap ℂ (Ultra U) (D c) := rfl

abbrev mixedField (U : Ultrafilter ι) :=
  IntermediateField.adjoin (algSamples U) (range (algebraMap ℂ (Ultra U)))

theorem mixed_constant (c : ℂ) : algebraMap ℂ (Ultra U) c ∈ mixedField U :=
  IntermediateField.subset_adjoin _ _ (mem_range_self c)

theorem mixed_sample {y : Ultra U} (hy : y ∈ algSamples U) : y ∈ mixedField U :=
  (mixedField U).algebraMap_mem ⟨y,hy⟩

theorem liftDeriv_mixed (D : Derivation ℚ ℂ ℂ) {z : Ultra U} (hz : z ∈ mixedField U) :
    liftDeriv U D z ∈ mixedField U := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x h =>
    obtain ⟨c,rfl⟩ := h
    rw [liftDeriv_constant]
    exact mixed_constant _
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add _ _ _ _ h g => rw [map_add]; exact add_mem h g
  | mul _ _ hx hy h g =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem hx g) (mul_mem hy h)
  | inv x hx h =>
    rw [Derivation.leibniz_inv,smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) _)) h

end EAC.Theorem2A
end
