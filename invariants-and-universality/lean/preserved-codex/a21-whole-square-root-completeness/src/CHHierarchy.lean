import CHGuard

/-! A continuous fixed-torus realization with a genuinely separated
family of finite decorated names. This is a finite-language and metric
result. The reversal clause refers only to the prescribed actions. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
open MeasureTheory
open scoped ContDiff

theorem separated_hierarchy (e : Tolerances) :
    Continuous (toral e) ∧ ∀ T : Trees,
    (ContDiff ℝ ∞ (toral e T).up ∧ ContDiff ℝ ∞ (toral e T).rev ∧
      LeftInverse (toral e T).rev (toral e T).up ∧ LeftInverse (toral e T).up (toral e T).rev ∧
      MeasurePreserving (toral e T).torus area area ∧
      MeasurePreserving (toral e T).torus.symm area area) ∧
    (∀ n, (H T e n).val = Scale.rows n (Variable.rank T n) ∧
      W T e n = (bank T e n).entry (stage T e n).past ∧
      Readable (input T e n) ∧ Injective (decorated T e n) ∧
      allRows T e n (beta n)) ∧
    (∀ n t (h : t ≤ Variable.rank T n) (j k : Row T (n+1)),
      π T (h.trans (inc T n)) j = π T (h.trans (inc T n)) k ↔
      ∀ z, π T h (input T e n j z) = π T h (input T e n k z)) ∧
    (∀ n t (h : t+1 ≤ Variable.rank T n) (q : Q T ((Nat.le_succ t).trans h)),
      Nat.card {y : Q T h // lower T (Nat.le_succ t) h y = q} = 2^(4*Scale.E n)) ∧
    ((∃ g : ℕ → Branch.Vector, (∀ t, parity (g t) = 1) ∧
      (∀ t, ∀ᶠ n in atTop, present T n t (g t)) ∧ Compatible T g ∧ reversing T e g) ↔
      HasBranch T) ∧
    (∀ t, ∃ α : ℝ, 0 < α ∧ ∀ n ≥ born T (t+1), ∀ h : t+1 ≤ Variable.rank T n,
      ∀ j k : Row T n, π T h j ≠ π T h k →
      ∀ o a p b : ℕ, o+a ≤ (θ T e n).q → p+b ≤ (θ T e n).q →
      (θ T e n).q ≤ a*twistedScale T e n → (θ T e n).q ≤ b*twistedScale T e n →
      α < fbar (crop (decorated T e n j) o a) (crop (decorated T e n k) p b)) := by
  refine ⟨(toral_law e).1,fun T => ?_⟩
  obtain ⟨a,b,c,d,f,g,_⟩ := (toral_law e).2 T
  refine ⟨⟨a,b,c,d,f,g⟩,fun n => ⟨heights T e n,used T e n,unique_offsets T e n,
    decorated_inj T e n,all_rows T e n⟩,fun _ _ h => product_rule T e h,?_,
    reversal_iff T e,twisted_separation T e⟩
  exact fun _ _ h => ((Variable.variable_hierarchy e).2 T).2.2.2.2.1 _ _ h

end ToralAbC.Nested.Channel
