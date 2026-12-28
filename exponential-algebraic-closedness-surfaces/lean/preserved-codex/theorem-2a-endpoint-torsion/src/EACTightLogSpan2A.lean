module
public import EACTightDerivations2A
public import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Theorem 2A. Finite tests on the rational exponent span

For a derivation over the rationals the logarithmic derivative of
the actual exponential is a rational-linear map of its argument.
Restricting those maps to the fixed finite span yields a finite
simultaneous test for algebraic exponential values. There is no
analytic differentiation of the complex exponential in this argument.
-/
@[expose] public section
noncomputable section
open Filter Set EAC.ResultI.Count.HP.Path
namespace EAC.Theorem2A
variable {ι κ E : Type} {n : ℕ} {U : Ultrafilter ι}

theorem dlog_mul {F K : Type} [Field F] [Field K] [Algebra F K]
    (D : Derivation F K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x*y) / (x*y) = D x / x + D y / y := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

theorem dlog_div {F K : Type} [Field F] [Field K] [Algebra F K]
    (D : Derivation F K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x/y) / (x/y) = D x / x - D y / y := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

def logExp (D : Derivation ℚ ℂ ℂ) : ℂ →ₗ[ℚ] ℂ :=
  AddMonoidHom.toRatLinearMap {
    toFun := fun x => D (Complex.exp x) / Complex.exp x
    map_zero' := by simp
    map_add' := fun x y => by
      rw [Complex.exp_add]
      exact dlog_mul D (Complex.exp_ne_zero x) (Complex.exp_ne_zero y) }

theorem all_deriv_zero {x : ℂ} (h : ∀ D : Derivation ℚ ℂ ℂ, D x = 0) : IsAlgebraic ℚ x := by
  by_contra ht
  obtain ⟨D,_,he,_⟩ := Residue.residue_field (C := ℚ) x 0 ht 0 (fun _ => 1)
    (fun _ => one_ne_zero)
  exact zero_ne_one ((h D).symm.trans he)

theorem finite_simultaneous [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (L : κ → E →ₗ[ℚ] ℂ) : ∃ s : Finset κ, ∀ x, (∀ i ∈ s, L i x = 0) → ∀ i, L i x = 0 := by
  classical
  let Z (s : Finset κ) := ⨅ i ∈ s, LinearMap.ker (L i)
  have hz (s : Finset κ) (x : E) : x ∈ Z s ↔ ∀ i ∈ s, L i x = 0 := by
    simp only [Z,Submodule.mem_iInf,LinearMap.mem_ker]
  have hex : ∃ d : ℕ, ∃ s, Module.finrank ℚ (Z s) = d := ⟨_,∅,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec hex
  refine ⟨s,fun x hx i => ?_⟩
  have sub : Z (insert i s) ≤ Z s := fun y hy =>
    (hz _ _).mpr fun j hj => (hz _ _).mp hy j (Finset.mem_insert_of_mem hj)
  have he : Z (insert i s) = Z s := Submodule.eq_of_le_of_finrank_le sub
    (hs.le.trans (Nat.find_min' hex ⟨insert i s,rfl⟩))
  exact (hz _ _).mp (he.symm ▸ (hz s x).mpr hx : x ∈ Z (insert i s)) i (Finset.mem_insert_self _ _)

theorem finite_log_test (a : Vec n) :
    ∃ s : Finset (Derivation ℚ ℂ ℂ), ∀ x ∈ Gamma a,
      (∀ D ∈ s, logExp D x = 0) → IsAlgebraic ℚ (Complex.exp x) := by
  have : FiniteDimensional ℚ (Gamma a) := FiniteDimensional.span_of_finite _ (finite_range a)
  obtain ⟨s,h⟩ := finite_simultaneous (fun D => (logExp D).comp (Gamma a).subtype)
  refine ⟨s,fun x hx hz => all_deriv_zero fun D => ?_⟩
  have hh : D (Complex.exp x) / Complex.exp x = 0 := h ⟨x,hx⟩ hz D
  exact (div_eq_zero_iff.mp hh).resolve_right (Complex.exp_ne_zero x)

def sampleExp (U : Ultrafilter ι) (f : ι → ℂ) := sample U (fun i => Complex.exp (f i))

theorem sampleExp_ne_zero (U : Ultrafilter ι) (f : ι → ℂ) : sampleExp U f ≠ 0 :=
  sample_ne_zero.mpr (Eventually.of_forall fun _ => Complex.exp_ne_zero _)

theorem sampleExp_sub (U : Ultrafilter ι) (f g : ι → ℂ) :
    sampleExp U (f-g) = sampleExp U f / sampleExp U g := by
  change sample U (fun i => Complex.exp (f i - g i)) =
    sample U (fun i => Complex.exp (f i) / Complex.exp (g i))
  exact sample_eq.mpr (Eventually.of_forall fun _ => Complex.exp_sub _ _)

theorem sampleExp_dlog (U : Ultrafilter ι) (D : Derivation ℚ ℂ ℂ) (f : ι → ℂ) :
    liftDeriv U D (sampleExp U f) / sampleExp U f = sample U (fun i => logExp D (f i)) := rfl

theorem sampled_algebraic_of_derivations {a : Vec n} {f : ι → ℂ}
    (hf : ∀ᶠ i in (U : Filter ι), f i ∈ Gamma a)
    (h : ∀ D : Derivation ℚ ℂ ℂ, liftDeriv U D (sampleExp U f) / sampleExp U f = 0) :
    sampleExp U f ∈ algSamples U := by
  obtain ⟨s,hs⟩ := finite_log_test a
  have ht : ∀ᶠ i in (U : Filter ι), ∀ D ∈ s, logExp D (f i) = 0 :=
    (eventually_all_finset _).mpr fun D _ => sample_zero.mp
      ((sampleExp_dlog U D f).symm.trans (h D))
  exact algSamples_mem.mpr ((hf.and ht).mono fun i hi => hs (f i) hi.1 hi.2)

end EAC.Theorem2A
end
