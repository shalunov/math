module
public import EACTightDerivations2A
public import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Theorem 2A. Finite control of derivatives of algebraic samples

Over the compositum of constant complex numbers and varying algebraic
numbers, finitely many complex constants suffice to determine the
derivative of an algebraic element. In characteristic zero the derivative
of its minimal polynomial is nonzero at the element.
-/
@[expose] public section
noncomputable section
open Set Filter
namespace EAC.Theorem2A

variable {B F K : Type} [Field B] [Field F] [Field K] [CharZero F]
variable [Algebra B F] [Algebra B K] [Algebra F K] [IsScalarTower B F K]

theorem kill_from_coefficients (D : Derivation B K K) {x : K} (hx : IsAlgebraic F x)
    (h : ∀ i ∈ (minpoly F x).support, D (algebraMap F K ((minpoly F x).coeff i)) = 0) :
    D x = 0 := by
  let p := minpoly F x
  have hz : (D.compAlgebraMap F).mapCoeffs p = 0 := by
    apply PolynomialModule.ext
    apply Finsupp.ext
    intro i
    rw [Derivation.mapCoeffs_apply,Derivation.compAlgebraMap_apply,PolynomialModule.coeff_zero]
    by_cases hi : i ∈ p.support
    · exact h i hi
    rw [Polynomial.notMem_support_iff.mp hi,map_zero,map_zero]
    rfl
  have he := D.apply_aeval_eq x p
  have hv : Polynomial.aeval x p = 0 := minpoly.aeval _ _
  rw [hv,map_zero,hz,map_zero,map_zero,zero_add,smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero hv)

variable {ι : Type} {U : Ultrafilter ι}

abbrev sampleD (U : Ultrafilter ι) := Derivation (algSamples U) (Ultra U) (Ultra U)

def ControlsD (U : Ultrafilter ι) (x : Ultra U) :=
  ∃ s : Finset ℂ, ∀ D : sampleD U, (∀ c ∈ s, D (algebraMap ℂ (Ultra U) c) = 0) → D x = 0

theorem ControlsD.const (U : Ultrafilter ι) (c : ℂ) : ControlsD U (algebraMap ℂ (Ultra U) c) :=
  ⟨{c},fun _ h => h c (Finset.mem_singleton_self _)⟩

theorem ControlsD.mixed {x : Ultra U} (h : x ∈ mixedField U) : ControlsD U x := by
  classical
  induction h using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c,rfl⟩ := hx
    exact ControlsD.const U c
  | algebraMap c => exact ⟨∅,fun D _ => D.map_algebraMap c⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t,fun D hD => ?_⟩
    rw [map_add,hs D (fun _ h => hD _ (Finset.mem_union_left t h)),
      ht D (fun _ h => hD _ (Finset.mem_union_right s h)),zero_add]
  | mul x y _ _ hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t,fun D hD => ?_⟩
    rw [Derivation.leibniz,hs D (fun _ h => hD _ (Finset.mem_union_left t h)),
      ht D (fun _ h => hD _ (Finset.mem_union_right s h)),smul_zero,smul_zero,zero_add]
  | inv x _ hx =>
    obtain ⟨s,hs⟩ := hx
    exact ⟨s,fun D hD => by rw [Derivation.leibniz_inv,hs D hD,smul_zero]⟩

theorem ControlsD.alg {x : Ultra U} (h : IsAlgebraic (mixedField U) x) :
    ControlsD U x := by
  classical
  let p := minpoly (mixedField U) x
  choose s hs using fun i => ControlsD.mixed (p.coeff i).property
  refine ⟨p.support.biUnion s,fun D hD => kill_from_coefficients D h ?_⟩
  exact fun i hi => hs i D (fun c hc => hD c (Finset.mem_biUnion.mpr ⟨i,hi,hc⟩))

theorem ControlsD.family {κ : Type} [Fintype κ] {x : κ → Ultra U}
    (h : ∀ i, ControlsD U (x i)) :
    ∃ s : Finset ℂ, ∀ D : sampleD U, (∀ c ∈ s, D (algebraMap ℂ (Ultra U) c) = 0) →
      ∀ i, D (x i) = 0 := by
  classical
  choose s hs using h
  exact ⟨Finset.univ.biUnion s,fun D hD i => hs i D (fun c hc => hD c
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hc⟩))⟩

end EAC.Theorem2A
end
