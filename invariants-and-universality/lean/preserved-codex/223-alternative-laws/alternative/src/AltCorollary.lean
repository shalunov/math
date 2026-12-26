import AltVector
import AltExternal

/-! Least-Supports.tex L301–338, transitive-model conditional assembly.
The hypotheses retain the exact old model and spell out the new open
measure and realization inputs. No existence of a model is asserted. -/
open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical ENNReal
noncomputable section
namespace IU223.Alt

set_option maxHeartbeats 200000
set_option maxRecDepth 1000
variable {M : U} {Z : TransitiveZF M} {α : Type*} {A : Box Z α}
variable {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J}


def LocalLifts (Z : TransitiveZF M) :=
  ∀ {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J} (a : Base L) (F : Family L K),
    Nonempty (Representatives a F)

theorem common_lower_with_laws
    (M : U) (Z : TransitiveZF M) (ad : AD M)
    (measure_transfer : AD M → InternalProbability Z)
    (regularity_transfer : AD M → BorelAccuracy Z)
    (singleton_transfer : AD M → Singletons Z)
    (splitting_transfer : AD M → Splitting Z)
    (product_transfer : AD M → ProductInput Z)
    (sampling_transfer : AD M → Sampling Z)
    (local_transfer : AD M → LocalLifts Z)
    {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J}
    (a : Base L) (F : Family L K) :
    ∃ S : J → Finset I, Supports a F S ∧
      (Full fun x => ∀ u : Finset J, u.Nonempty →
        ((∃ i, ∀ j ∈ u, i ∈ S j) ↔
          ∃ d ∈ M, IsDeg M d ∧ (∀ j ∈ u, degreeLE M d (out a F j x)) ∧
            ¬ ∀ j ∈ u, 0 < mass (fun y => degreeLE M d (out a F j y)))) ∧
      (∀ {I' : Type} {L' : ListIndex Z I'} (a' : Base L') (F' : Family L' K)
          (T : J → Finset I'), Supports a' F' T → distribution a F = distribution a' F' →
          ∀ u : Finset J, u.Nonempty → (Hit S u ↔ Hit T u)) ∧
      (∀ j k, PairLaw a F j k ↔ Disjoint (S j) (S k)) ∧
      (Pairwise (PairLaw a F) → JointLaw a F) ∧
      (Pairwise (PairLaw a F) → ∀ r : Representatives a F, ∀ b ∈ M,
        (mass fun x => (vector a F x).val ∈ b) =
          mass fun z => vec K (fun j => deg M (r.pick j (fresh K j z)).val) ∈ b) ∧
      (∀ j k (u v : Observation Z), lawEq (observe a F j) u → lawEq (observe a F k) v →
        (pairWith a F j k u v ↔ Disjoint (S j) (S k))) ∧
      (∃ f : Raw K, Valid a F f) ∧
      (∀ f : Raw K, Valid a F f →
        (∀ b ∈ M, rate (independent f) (quotient K b) = copyValue a F b) ∧
        (jointWith a F (independent f) ↔ JointLaw a F)) ∧
      (∀ μ : Laws K, Lift a F μ →
        (∃ w : Raw K, ProductOf μ w) ∧
        ∀ w : Raw K, ProductOf μ w →
          (∀ b ∈ M, rate w (quotient K b) = copyValue a F b) ∧
          (jointWith a F w ↔ JointLaw a F) ∧
          (∀ u : J → Observation Z, (∀ j, lawEq (observe a F j) (u j)) →
            Pairwise (fun j k => pairWith a F j k (u j) (u k)) → jointWith a F w)) ∧
      (∀ μ ν : Laws K, Lift a F μ → Lift a F ν →
        ∀ f g : Raw K, ProductOf μ f → ProductOf ν g →
          ∀ b ∈ M, rate f (quotient K b) = rate g (quotient K b)) := by
  have H := measure_transfer ad
  have B := regularity_transfer ad
  have T := splitting_transfer ad
  have P := product_transfer ad
  obtain ⟨r⟩ := local_transfer ad a F
  obtain ⟨S,sup,common,law,pairwise_iff,joint,same⟩ :=
    internal_common_lower_of_inputs M Z ad measure_transfer regularity_transfer singleton_transfer a F
  refine ⟨S,sup,common,law,pairwise_iff,joint,same,?_,⟨original r,original_valid r⟩,?_,?_,?_⟩
  · intro j k u v hu hv
    exact (pair_with_iff H B hu hv).trans (pairwise_iff j k)
  · intro f hf
    refine ⟨fun _ hb => compare_with_outputs H B T P r hf hb,?_⟩
    apply forall_congr'
    intro b
    apply forall_congr'
    intro hb
    rw [compare_with_outputs H B T P r hf hb]
    rfl
  · intro μ h
    obtain ⟨ex,ev,iff'⟩ := every_lift H B T P (sampling_transfer ad) r h
    refine ⟨ex,fun w hw => ⟨ev w hw,iff' w hw,?_⟩⟩
    intro u hu hpair
    exact (iff' w hw).mpr (joint fun j k ne => (pair_with_iff H B (hu j) (hu k)).mp (hpair ne))
  · exact fun _ _ h k _ _ hf hg => different_laws T B P h k hf hg

end IU223.Alt
