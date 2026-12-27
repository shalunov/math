import VCounts

/-! A variable-history construction on the original domain. The last clause
is an obstruction for this encoder even on entire decorated words. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History


open MeasureTheory
open scoped ContDiff

theorem variable_hierarchy (e : Tolerances) :
    Continuous (limit e) ∧ ∀ T : Trees,
    (ContDiff ℝ ∞ (limit e T).up ∧ ContDiff ℝ ∞ (limit e T).rev ∧
      MeasurePreserving (limit e T).torus area area ∧
      MeasurePreserving (limit e T).torus.symm area area) ∧
    (∀ n, height T e n = Scale.rows n (rank T n) ∧
      actual T e n = (frame T e n).entry (phase T e n).past ∧
      ∀ j x, Fintype.card {z : Column T e n // old T e n j z = x} =
        2^exponent T n * (angle T e n).q * Scale.p (n+1)^2) ∧
    (∀ t, ∃ n, born T (t+1) = n+1 ∧ rank T n = t ∧
      ∃ h : t+1 ≤ rank T (n+1), ∀ j k,
        π T h j = π T h k ↔ ∀ z : Column T e n,
          Window.central (Scale.p (n+1)) (frame T e n).grid.J ((run T e).step e n).k.val z.val →
          name T e false n (old T e n j z) = name T e false n (old T e n k z)) ∧
    (∀ n t (h : t ≤ rank T n) (i : ℕ) (j k : Row T (n+i)),
      π T (h.trans (rank_mono T (Nat.le_add_right n i))) j =
        π T (h.trans (rank_mono T (Nat.le_add_right n i))) k ↔
        trace T e h i j = trace T e h i k) ∧
    (∀ n t (h : t+1 ≤ rank T n) (q : Q T ((Nat.le_succ t).trans h)),
      Nat.card {y : Q T h // lower T (Nat.le_succ t) h y = q} = 2^(4*Scale.E n)) ∧
    (OddActions T e ↔ HasBranch T) ∧
    (∀ n, ∃ j k : Row T (n+1), π T (level_one T n) j ≠ π T (level_one T n) k ∧
      (∀ g, move T (level_one T n) g (π T (level_one T n) j) ≠ π T (level_one T n) k) ∧
      Spacer.fbar (name T e true (n+1) j) (name T e true (n+1) k) ≤ 1 / ((n+1 : ℕ) : ℝ)) := by
  refine ⟨limit_continuous e,fun T => ?_⟩
  obtain ⟨hu,hr,_,_,ha,hb,_⟩ := (smooth_realization e).2 T
  refine ⟨⟨hu,hr,ha,hb⟩,fun n => ⟨height_eq T e n,realized T e n,uniform_language T e n⟩,
    ?_,fun _ _ h => propagated T e h,fun _ _ h => adjacent T h,
    odd_actions_iff T e,small_outside_orbit T e⟩
  intro t
  obtain ⟨n,hn,ht,_,hc⟩ := birth_test T e t
  exact ⟨n,hn,ht,hc⟩

end ToralAbC.Nested.Variable
