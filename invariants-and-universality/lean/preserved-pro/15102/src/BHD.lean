import BBorel
import BTCard
import Mathlib.LinearAlgebra.Dimension.Free

/-!
A realization of the full-dimensional central vector space in the
countable-field Borel argument. The sequence model has coordinatewise
Borel vector operations, including in positive characteristic.
-/
namespace Blocks
open Cardinal
variable (k : Type) [Field k] [Countable k]

theorem d_card : #(ℕ → k) = continuum := by
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact power_aleph0_of_le_continuum (two_le_iff.mpr ⟨0,1,zero_ne_one⟩)
    ((mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum)

theorem d_rank : Module.rank k (ℕ → k) = continuum := by
  apply le_antisymm ((rank_le_card k _).trans_eq (d_card k))
  let c := Module.Free.chooseBasis k (ℕ → k)
  have gen : Width.AlgGenerates (0 : (ℕ → k) →ₗ[k] (ℕ → k) →ₗ[k] (ℕ → k)) c := by
    intro P zero seed add smul _ x
    have hx : x ∈ Submodule.span k (Set.range c) := by rw [c.span_eq]; trivial
    exact Submodule.span_induction (p := fun y _ => P y)
      (by rintro _ ⟨i,rfl⟩; exact seed i) zero (fun a b _ _ => add a b)
      (fun a b _ => smul a b) hx
  have h := gen_card gen (le_max_left ℵ₀ (Module.rank k (ℕ → k)))
    ((mk_le_aleph0_iff.mpr inferInstance).trans (le_max_left _ _))
    (c.mk_eq_rank''.trans_le (le_max_right _ _))
  rw [d_card] at h
  exact (le_max_iff.mp h).resolve_left aleph0_lt_continuum.not_ge

theorem into_d {A : Type} [AddCommGroup A] [Module k A] (ha : #A ≤ continuum) :
    ∃ f : A →ₗ[k] (ℕ → k), Function.Injective f := by
  apply rank_le_iff_exists_linearMap.mp
  rw [d_rank]
  exact (rank_le_card k A).trans ha

variable [MeasurableSpace k] [MeasurableSingletonClass k]

omit [Field k] in
theorem d_standard : StandardBorelSpace (ℕ → k) := inferInstance

theorem d_add : Measurable (fun p : (ℕ → k) × (ℕ → k) => p.1 + p.2) := by
  apply Measurable.of_eval
  intro i
  have ev : Measurable (fun x : ℕ → k => x i) := measurable_pi_apply i
  exact (measurable_of_countable (fun q : k × k => q.1 + q.2)).comp
    ((ev.comp measurable_fst).prodMk (ev.comp measurable_snd))

theorem d_neg : Measurable (fun p : ℕ → k => -p) := by
  apply Measurable.of_eval
  intro i
  have ev : Measurable (fun x : ℕ → k => x i) := measurable_pi_apply i
  exact (measurable_of_countable (fun q : k => -q)).comp ev

theorem d_smul (r : k) : Measurable (fun p : ℕ → k => r • p) := by
  apply Measurable.of_eval
  intro i
  have ev : Measurable (fun x : ℕ → k => x i) := measurable_pi_apply i
  exact (measurable_of_countable (fun q : k => r • q)).comp ev

end Blocks
