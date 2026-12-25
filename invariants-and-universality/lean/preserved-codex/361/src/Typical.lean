import Comparison
import BorelDepth
import AnalyticBranches
import BranchSet

/-! Typical comparison for two Borel readings on one Polish space. -/
namespace SingleRows
open FirstOrder MeasureTheory Ordinal Filter

variable {L : Language.{0,0}} [∀ k, Countable (L.Functions k)]
  [∀ k, Countable (L.Relations k)] {X : Type*} [MeasurableSpace X]
  [TopologicalSpace X] [PolishSpace X] [BorelSpace X] {M N : X → L.Structure ℕ}

theorem iso_analytic (m : Reading M) (n : Reading N) :
    AnalyticSet {x | Nonempty (Iso (M x) (N x))} := by
  simpa only [branch_iff] using branches_analytic m n

/-- The same countable depth and Borel comparison work off a set that is
both null and meagre. On the Borel core of failures every node has rank
strictly below this depth. -/
theorem typical_comparison (m : Reading M) (n : Reading N) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ ξ : Ordinal.{0}, ξ < ω₁ ∧ MeasurableSet {x | Agree (M x) (N x) ξ []} ∧
      ∃ S : Set X, MeasurableSet S ∧ S ∈ ae μ ∧ S ∈ residual X ∧
        (∀ x ∈ S, Agree (M x) (N x) ξ [] ↔ Nonempty (Iso (M x) (N x))) ∧
        MeasurableSet {x | x ∈ S ∧ ¬ Nonempty (Iso (M x) (N x))} ∧
        ∀ x ∈ S, ¬ Nonempty (Iso (M x) (N x)) →
          ∃ w : WellFounded (Child (M x) (N x)), ∀ s, (w.apply s).rank < ξ := by
  obtain ⟨ξ,hξ,S,hS,hae,hres,b⟩ := typical_rank (child_borel m n) μ
  have hc : (Set.Iic ξ).Countable :=
    (Cardinal.countable_Iio_of_lt_omega_one ((Cardinal.isSuccLimit_omega 1).succ_lt hξ)).mono
      fun β (h : β ≤ ξ) => show β < Order.succ ξ from Order.lt_succ_iff.mpr h
  have mb := agree_borel m n ξ hc []
  have cmp (x : X) (hx : x ∈ S) : Agree (M x) (N x) ξ [] ↔ Nonempty (Iso (M x) (N x)) := by
    refine ⟨fun h => ?_, fun hi => iso_agree hi ξ⟩
    rcases root_comparison h with ⟨w,le⟩|br
    · exact ((b x hx [] (w.apply [])).not_ge le).elim
    · exact branch_iff.mp br
  refine ⟨ξ,hξ,mb,S,hS,hae,hres,cmp,?_,fun x hx hi => ⟨wf_iff.mpr hi,fun s => b x hx s _⟩⟩
  convert hS.diff mb using 1
  ext x
  change x ∈ S ∧ ¬ Nonempty (Iso (M x) (N x)) ↔ x ∈ S ∧ ¬ Agree (M x) (N x) ξ []
  exact and_congr_right fun hx => not_congr (cmp x hx).symm

end SingleRows
