module
public import CycleTheorem
public import IUPrintedBorelTensorEquivalenceStock
public import IUPrintedBorelTensorAlternateWrapStock
public import IUPrintedBorelTensorFamilyWrapStock

/-! The Borel host consequences used in the simultaneous continuum model. -/

@[expose] public section
namespace IU.Model1636

open InvariantsUniversality
open scoped Classical Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots BorelTensors
open Function KunenBorel BorelTensors

set_option synthInstance.maxSize 512

/-- The fixed output is the public realization of D_X. Its values are preserved
by equality, including when the input embeddings must all coincide. -/
def FixedOutputHosts (K : Type) : Prop :=
  BorelAddStructure FixedAmbient ∧
  ∀ n : ℕ,
    BorelAddStructure (TensorInput n) ∧
    BorelAddStructure (FixedAlternatingInput n) ∧
    (∃ F : MultilinearMap ℤ (fun _ : Fin (n + 1) => TensorInput n) FixedAmbient,
      Measurable F ∧
      ∀ (A : Fin (n + 1) → Type) [∀ i, AddCommGroup (A i)], (∀ i, #(A i) ≤ #K) →
      ∀ f : MultilinearMap ℤ A FixedAmbient,
        ∃ e : ∀ i, A i →ₗ[ℤ] TensorInput n,
          (∀ i, Injective (e i)) ∧ ∀ x, F (fun i => e i (x i)) = f x) ∧
    (∃ F : (FixedAlternatingInput n) [⋀^Fin (n + 1)]→ₗ[ℤ] FixedAmbient,
      Measurable F ∧
      ∀ (A : Type) [AddCommGroup A], #A ≤ #K →
      ∀ f : A [⋀^Fin (n + 1)]→ₗ[ℤ] FixedAmbient,
        ∃ e : A →ₗ[ℤ] FixedAlternatingInput n,
          Injective e ∧ ∀ x, F (fun i => e (x i)) = f x)

/-- Positive conclusions of §§16.2.1 and 16.2.6 at the common guest bound.
The family and cyclic cases quantify over all countable operation sets,
including empty and unary signatures. -/
def BorelHosts (K : Type) : Prop :=
  HaveBorelTable K ∧
  (∀ r ≥ 2, HaveBorelTensor K r) ∧
  HaveBorelClassTwo K ∧
  HaveBorelAbstractExponent K 4 ∧
  (∀ e ≥ 3, HaveBorelFixedExponent K e ∧ HaveBorelAbstractExponent K e) ∧
  (∀ n ≥ 2, HaveBorelFixedDerived K n ∧ HaveBorelAbstractDerived K n) ∧
  (∀ r ≥ 2, ∃ B : ConcreteBorelAlternating r, B.Universal K) ∧
  FixedOutputHosts K ∧
  (∀ (I O J : Type) [Countable J] (n : J → ℕ)
      (src : ∀ j, Fin (n j + 1) → I) (out : J → O),
    ∃ B : ConcreteBorelFamily n src out, B.Universal K) ∧
  (∀ (I J : Type) [Countable J] (n : J → ℕ)
      (src : ∀ j, Fin (n j + 1) → I) (out : J → I),
    BorelCycles.Universal K n src out)

theorem borelHosts_of_kunen {K : Type} (hk : ℵ₀ ≤ #K)
    (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K) : BorelHosts K := by
  obtain ⟨table, _, tensors, groups, expFour⟩ :=
    printed_borel_equivalence hk hkc 2 le_rfl
  refine ⟨table.mp hK, tensors.mp hK, groups.mp hK, expFour.mp hK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨fixed, external, _, _⟩ := printed_borel_equivalence_bounded hk hkc e 2 he le_rfl
    exact ⟨fixed.mp hK, external.mp hK⟩
  · intro n hn
    obtain ⟨_, _, fixed, external⟩ := printed_borel_equivalence_bounded hk hkc 3 n le_rfl hn
    exact ⟨fixed.mp hK, external.mp hK⟩
  · exact fun r hr => (printed_borel_equivalence_alternating hk hkc r hr).mp hK
  · exact ⟨baddFixedAmbient, fun n =>
      ⟨baddTensorInput n, baddFixedAlternatingInput n,
        fixed_borel_integral_tensor hk hkc hK n, fixed_borel_alternating_tensor hk hkc hK n⟩⟩
  · intro I O J _ n src out
    exact actual_borel_family_universal hk hkc hK n src out
  · intro I J _ n src out
    exact BorelCycles.universal_of_kunen hk hkc hK

#print axioms borelHosts_of_kunen

end IU.Model1636
