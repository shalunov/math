import IUCountable
import IUAnalyticBP

/-! Isomorphism of two Borel families is analytic. We never need the
classification equivalence on the target to be Borel. -/
open Set Function Filter Topology MeasureTheory
namespace InvariantsUniversality.ShaniFilter

variable {A : Type} [MeasurableSpace A] {f g : A → Table}

theorem isoWitness_meas (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {z : A × (ℕ → ℕ) | Bijective z.2 ∧ Preserves (f z.1) (g z.1) z.2} := by
  have bij : Measurable fun z : A × (ℕ → ℕ) => Bijective z.2 :=
    .and (.forall fun i => .forall fun j =>
      ((measurable_pi_apply i).comp measurable_snd |>.eq ((measurable_pi_apply j).comp measurable_snd)).imp (measurable_const (a := i = j)))
      (.forall fun _ => .exists fun _ => measurable_snd.eval.eq_const _)
  have aux (a b : Table) (σ : ℕ → ℕ) : Preserves a b σ ↔
      ∀ k i (t u : Fin k → ℕ), (∀ j, σ (t j) = u j) → a ⟨k,i,t⟩ = b ⟨k,i,u⟩ := by
    refine ⟨fun h k i t u e => ?_,fun h k i t => h k i t _ (fun _ => rfl)⟩
    rw [h, show σ ∘ t = u from funext e]
  simp_rw [aux]
  exact (bij.and (.forall fun i => .forall fun j => .forall fun _ => .forall fun _ =>
    (Measurable.forall fun _ => measurable_snd.eval.eq_const _).imp
      ((hf.comp measurable_fst).eval.eq (hg.comp measurable_fst).eval))).setOf

theorem iso_baire [TopologicalSpace A] [PolishSpace A] [BorelSpace A]
    (hf : Measurable f) (hg : Measurable g) : BaireMeasurableSet {x | Iso (f x) (g x)} := by
  have e : {x | Iso (f x) (g x)} =
      Prod.fst '' {z : A × (ℕ → ℕ) | Bijective z.2 ∧ Preserves (f z.1) (g z.1) z.2} := by
    ext x
    constructor
    · rintro ⟨σ,h⟩
      exact ⟨(x,σ),⟨σ.bijective,h⟩,rfl⟩
    · rintro ⟨⟨y,σ⟩,⟨hσ,h⟩,rfl⟩
      exact ⟨Equiv.ofBijective σ hσ,h⟩
  rw [e]
  exact analytic_baire ((isoWitness_meas hf hg).analyticSet.image_of_continuous continuous_fst)

end InvariantsUniversality.ShaniFilter
