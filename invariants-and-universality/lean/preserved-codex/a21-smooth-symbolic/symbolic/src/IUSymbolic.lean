import IUTwistedTest

/-! One all-stage construction on the same type of trees, tolerance schedule,
row prescriptions and normalized area torus. This theorem concerns finite
languages and their smooth realization at the preword-permutation level.
It makes no infinite symbolic conjugacy or complexity claim. -/
noncomputable section
open Function Equiv Filter Topology MeasureTheory
open scoped ContDiff
namespace ToralAbC.Symbolic
open Rule Branch

theorem symbolic_tree_family (e : Tolerances) :
    let B := Rule.book
    let R := B.path e
    let F := family B e
    (∀ n, height e n = 2^(12+n) ∧ copies e n = 2 ∧
      Criteria n (angle e n) (phase e n).s (rule e n) ∧
      Skew n (angle e n) (phase e n).s (rule e n) ∧
      Asymmetric n (angle e n) (phase e n).s (rule e n)) ∧
    Tendsto (height e) atTop atTop ∧
    StrictMono margin ∧ (∀ n, (margin n).Prime) ∧
    Summable (fun n => (1:ℝ) / margin n) ∧
    (∀ n, 2 * stripes e n * margin (n+1)^2 ∣ Rule.length e n ∧
      margin (n+1)^2 ∣ Rule.length e n / height e n ∧
      9*(ell e n)^2+2 ≤ ell e (n+1) ∧ (∑' i, loss e (n+i+1)) < loss e n) ∧
    (∀ n w j, κ e n w (indexEquiv e false n w j) = indexEquiv e true n w j ∧
      (name e true n w j).length = (angle e n).q) ∧
    (∀ b n T, ∀ᶠ S in 𝓝 T, selected e b n S = selected e b n T) ∧
    (∀ b n (T S : Trees) (j k : Row e n), selected e b n T j = selected e b n S k ↔
       cut (bits T) n = cut (bits S) n ∧ j = k) ∧
    (∀ T r Q m, classes e T r Q false m = classes e T r Q true m) ∧
    (∀ T n r (g : stageGroup T n r), Appears e T n r false g ↔ Appears e T n r true g) ∧
    (∀ T b, ReflectionThread e T b ↔ HasBranch T) ∧
    Continuous F ∧
    (∀ n w, let D := B.entry e n
      D.instruction.Implements e w ((R.step e n).h w) ∧
      ∀ z, rowLabel (s := (B.program.phase e n).s.val) (d := D.ratio.val)
        (D.instruction.perm w z) = D.letters w z) ∧
    Summable e.d ∧ Summable (fun n => 1 / ((R.ell e n).val : ℝ)) ∧
    (∀ n, (R.step e n).lower ≤ (R.ell e n).val ∧
      (R.step e n).divisor.val ∣ (R.ell e n).val ∧
      (R.phase e (n+1)).a.val = (R.phase e n).a.val +
        1 / (((R.step e n).k.val:ℝ) * (R.ell e n).val * (R.phase e n).a.q ^ 2)) ∧
    (∀ T n, Both (e.K n) (e.ε n / 16) (R.T e (bits T) n) (R.T e (bits T) (n+1)) ∧
      gap (R.T e (bits T) n) (R.T e (bits T) (n+1)) < e.ε n / 4 ∧
      Both (e.K n) (tail e.d n) (R.T e (bits T) n) (F T)) ∧
    (∀ T, TendstoUniformly (fun n => (R.T e (bits T) n).up) (F T).up atTop ∧
      TendstoUniformly (fun n => (R.T e (bits T) n).rev) (F T).rev atTop ∧
      ContDiff ℝ ∞ (F T).up ∧ ContDiff ℝ ∞ (F T).rev ∧
      LeftInverse (F T).rev (F T).up ∧ LeftInverse (F T).up (F T).rev ∧
      MeasurePreserving (F T).torus area area ∧
      MeasurePreserving (F T).torus.symm area area) ∧
    (∀ T S : Trees, ∀ n, (∀ i < n, T.val (node i) = S.val (node i)) →
      R.T e (bits T) n = R.T e (bits S) n ∧
      Both (e.K n) (tail e.d n + tail e.d n) (F T) (F S) ∧ gap (F T) (F S) < e.ε n) := by
  exact ⟨fun n => ⟨height_exact e n,two n e,stage_criteria n e,stage_skew n e,
      stage_asymmetry n e⟩,growing e,margin_strict,margin_prime,margin_sum,
    fun n => ⟨divisibility e n,multiplicity e n,fast n e,ell_tail e n⟩,
    fun n w j => ⟨κ_name e n w j,(name_length e true n w j).trans (real_length e n)⟩,
    selected_local e,fun b n _ _ _ _ => selected_injective e b n,transfer e,transfer_test e,
    reflected_branch e,smooth_tree_family Rule.book e⟩

end ToralAbC.Symbolic
