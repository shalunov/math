import RR.Truncate
open MeasureTheory Filter Set RR.Cube RR.Enum RR.Transport
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical Topology
namespace RR.Laws
noncomputable section

def bumps (p : ℕ) := bumpProbe p.unpair.1 p.unpair.2.unpair.1
  p.unpair.2.unpair.2.unpair.1 p.unpair.2.unpair.2.unpair.2
def probeCode (n d j s : ℕ) := Nat.pair 1 (Nat.pair n (Nat.pair d (Nat.pair j s)))
def approxMass (μ : Law) (n d j s : ℕ) :=
  ∫ x, (bumpProbe n d j s).f x ∂(μ : Measure Point)
def bumpMass (μ : Law) (z : Point) (j : ℕ) := ∫ x, bump z j x ∂(μ : Measure Point)
theorem bump_moment (μ : Law) (n d j s : ℕ) :
    moments (suite bumps) μ (probeCode n d j s) = approxMass μ n d j s := by
  simp only [moments,suite,probes,probeCode,Nat.unpair_pair,bumps,one_ne_zero,ite_false]
  rfl

theorem mass_bounds {z : Point} {n d : ℕ} (h : window (cuts z) n d) (μ : Law) (j s : ℕ) :
    (s=0 → approxMass μ n d j s ≤ bumpMass μ z j) ∧
    (s≠0 → bumpMass μ z j ≤ approxMass μ n d j s) := by
  have a : Integrable (bump z j) (μ : Measure Point) :=
    (integrable_const (1:ℝ)).mono' (bump_meas _ _).aestronglyMeasurable
      (Eventually.of_forall (bump_bound _ _))
  have y : Integrable (bumpProbe n d j s).f (μ : Measure Point) :=
    (BoundedContinuousFunction.mkOfCompact (⟨_,(bumpProbe n d j s).cont⟩ : C(Point,ℝ))).integrable _
  exact ⟨fun q => integral_mono y a (fun x => (bump_control h x j s).1 q),
    fun q => integral_mono a y (fun x => (bump_control h x j s).2 q)⟩

theorem mass_limit {z : Point} {d : ℕ → ℕ} (h : ∀ n, window (cuts z) n (d n))
    (μ : Law) (j s : ℕ) :
    Tendsto (fun n => approxMass μ n (d n) j s) atTop (𝓝 (bumpMass μ z j)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (bumpProbe _ _ _ _).cont.aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards with x
    have t := (bumpProbe n (d n) j s).bounded x
    rw [Real.norm_eq_abs,abs_of_nonneg t.1]
    exact t.2
  exact Eventually.of_forall fun x => bump_tendsto h x _ _

def guardMass (k : ℕ) (x : ℝ) :=
  if side k=0 then (uu k:ℝ) < dd k*x+vv k else dd k*x+vv k < (uu k:ℝ)

theorem guard_iff (z : Point) (μ : Law) (k : ℕ) :
    guardMass k (bumpMass μ z (ii k)) ↔
    ∃ n d, window (cuts z) n d ∧ guardMass k (approxMass μ n d (ii k) (side k)) := by
  unfold guardMass
  constructor
  · intro t
    choose w h using windows z
    have p := ((mass_limit h μ (ii k) (side k)).const_mul (dd k:ℝ)).add_const (vv k:ℝ)
    by_cases s : side k = 0
    · rw [ite_eq_left s] at t
      obtain ⟨n,b⟩ := (p.eventually (lt_mem_nhds t)).exists
      exact ⟨n,_,h n,by rw [ite_eq_left s]; exact b⟩
    rw [ite_eq_right s] at t
    obtain ⟨n,b⟩ := (p.eventually (gt_mem_nhds t)).exists
    exact ⟨n,_,h n,by rw [ite_eq_right s]; exact b⟩
  rintro ⟨n,d,h,u⟩
  have a := mass_bounds h μ (ii k) (side k)
  by_cases s : side k = 0
  · rw [ite_eq_left s] at u ⊢
    exact u.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left (a.1 s) (by positivity)) _)
  rw [ite_eq_right s] at u ⊢
  exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left (a.2 s) (by positivity)) _) u

theorem real_guard (f : ℕ → ℝ) (k : ℕ) : k ∈ realCuts f ↔ guardMass k (f (ii k)) := by
  simp only [realCuts,mem_ofPred_eq,guardMass]
  split <;> simp [sub_pos]

def probeRead (X : Record) (p : ℕ) := ∃ n d, window (row 1 X) n d ∧
  Nat.pair 0 (Nat.pair p.unpair.1
    (Nat.pair (probeCode n d (ii p.unpair.2) (side p.unpair.2)) p.unpair.2.unpair.2)) ∈ X

theorem probe_test : Test probeRead := by
  unfold probeRead
  apply test_ex
  apply test_ex
  apply Test.and
  · unfold window
    apply test_all (fun _ => .sum (projR .left) (.const 1))
    have q := seq_num (fun _ => projR .left) (fun _ => .right)
    exact (test_mem fun O => .pair (.const 1)
      (.pair .right (.pair (twoPow (projR (projL .left)))
      (.pair (q O) (.pair (.const 1) (.const 0)))))).and
      (test_mem fun O => .pair (.const 1) (.pair .right (.pair (twoPow (projR (projL .left)))
      (.pair (.sum (q O) (.const 1)) (.pair (.const 0) (.const 1))))))
  have q : Num (fun t => t.unpair.1.unpair.1.unpair.2) := fun _ => projR (projL .left)
  exact test_mem fun O => .pair (.const 0) (.pair (projL (projL .left))
    (.pair (.pair (.const 1) (.pair (projR .left) (.pair .right (.pair (projL (q O))
      (projR (projR (projR (projR (q O))))))))) (projR (q O))))

def massCuts (μ : ℕ → Law) (z : Point) : Record :=
  {p | p.unpair.2 ∈ realCuts (bumpMass (μ p.unpair.1) z)}
theorem probe_exact (μ : ℕ → Law) (z : Point) (p : ℕ) :
    probeRead (columns (allCuts (suite bumps) μ) (cuts z)) p ↔ p ∈ massCuts μ z := by
  simp only [probeRead,right_row,col_zero,allCuts,mem_ofPred_eq,Nat.unpair_pair,massCuts,real_guard,
    ii,side]
  unfold guardMass
  simp only [ dd,uu,vv,side,Nat.unpair_pair,bump_moment]
  exact (guard_iff z (μ p.unpair.1) p.unpair.2).symm

theorem bump_cuts {a z : Point} (h : Reduces (cuts a) (cuts z)) {μ : ℕ → Law}
    (u : Reduces (allCuts (suite bumps) μ) (cuts a)) : Reduces (massCuts μ z) (cuts z) :=
  Reduces.trans ⟨_,probe_test,Set.ext (probe_exact μ z)⟩ (col_pair (u.trans h) (Reduces.refl _))
end
end RR.Laws
