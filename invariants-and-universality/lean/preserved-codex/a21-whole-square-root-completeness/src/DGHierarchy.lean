import DGDrift

/-! A separated recursive family on the original fixed area torus.
The last equivalence concerns actual finite instruction comparisons.
It makes no assertion of a measure-theoretic classification. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
open MeasureTheory
open scoped ContDiff

theorem charted_hierarchy (e : Tolerances) :
    Continuous (realized e) ∧ ∀ T : Trees,
    (ContDiff ℝ ∞ (realized e T).up ∧ ContDiff ℝ ∞ (realized e T).rev ∧
      LeftInverse (realized e T).rev (realized e T).up ∧
      LeftInverse (realized e T).up (realized e T).rev ∧
      MeasurePreserving (realized e T).torus area area ∧
      MeasurePreserving (realized e T).torus.symm area area) ∧
    (∀ n, (phaseAt T e n).s.val = Scale.rows n (Variable.rank T n) ∧
      (alternate T).entry e n = words T (actual T e n) (phaseAt T e n).past ∧
      Readable (read T e n) ∧ Injective (twisted T e n) ∧
      allAt T e n (beta n)) ∧
    (∀ n t (h : t ≤ Variable.rank T n) (j k : Row T (n+1)),
      π T (h.trans (inc T n)) j = π T (h.trans (inc T n)) k ↔
      ∀ z, π T h (older T e n j z) = π T h (older T e n k z)) ∧
    (∀ n (h : Variable.rank T n+1 ≤ Variable.rank T (n+1)) (j k : Row T (n+1)),
      π T h j = π T h k ↔
      ∀ z : Sites T e n, Window.central (Scale.p (n+1)) (actual T e n).F.grid.J
        (actual T e n).k z.val → older T e n j z = older T e n k z) ∧
    (∀ n t (h : t+1 ≤ Variable.rank T n) (q : Q T ((Nat.le_succ t).trans h)),
      Nat.card {y : Q T h // lower T (Nat.le_succ t) h y = q} = 2^(4*Scale.E n)) ∧
    (∀ n t (h : t+1 ≤ Variable.rank T n) (j k : Row T (n+1)) (b : ZMod 2),
      columnsAgree T e h j k b ↔ ∃ g, present T n t g ∧ parity g = b ∧ responds T h j k g) ∧
    (∀ t, ∃ α : ℝ, 0 < α ∧ ∀ n ≥ born T (t+1), ∀ h : t+1 ≤ Variable.rank T n,
      ∀ j k : Row T n, π T h j ≠ π T h k →
      ∀ o a p b : ℕ, o+a ≤ (angleAt T e n).q → p+b ≤ (angleAt T e n).q →
      (angleAt T e n).q ≤ a*scale T e n → (angleAt T e n).q ≤ b*scale T e n →
      α < fbar (crop (twisted T e n j) o a) (crop (twisted T e n k) p b)) ∧
    (tightReadings T e ↔ HasBranch T) := by
  refine ⟨continuous_realized e,fun T => ?_⟩
  obtain ⟨a,b,c,d,f,g,_⟩ := (smooth_actual e).2 T
  refine ⟨⟨a,b,c,d,f,g⟩,fun n => ⟨actual_size T e n,actual_entry T e n,
    reading_unique T e n,lookup T e n,all_twisted T e n⟩,fun _ _ h => inherits T e h,
    fun _ h => at_split T e h,?_,fun _ _ h => columns_iff T e h,uniform_margin T e,
    reading_criterion T e⟩
  exact fun _ _ h => ((variable_hierarchy e).2 T).2.2.2.2.1 _ _ h

end ToralAbC.Nested.DualGauge
