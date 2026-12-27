import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

/-! Uniform estimates on all derivatives of lifts, in recursive Fréchet operator norms. -/
noncomputable section
open Filter Function Topology Set
open scoped ContDiff
namespace ToralAbC

abbrev V := ℝ × ℝ
abbrev Lattice := ℤ × ℤ
def vec (z : Lattice) : V := (z.1, z.2)

/-- Includes the value and *every* derivative through order k, on the entire plane. -/
def Bound : ℕ → {F : Type} → [NormedAddCommGroup F] → [NormedSpace ℝ F] →
    ℝ → (V → F) → (V → F) → Prop
  | 0, _, _, _, r, f, g => ∀ x, dist (f x) (g x) ≤ r
  | k+1, _, _, _, r, f, g => (∀ x, dist (f x) (g x) ≤ r) ∧
      Bound k r (fderiv ℝ f) (fderiv ℝ g)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g h : V → F} {r s : ℝ} {k j : ℕ}

theorem Bound.val (b : Bound k r f g) : ∀ x, dist (f x) (g x) ≤ r := by
  cases k with
  | zero => exact b
  | succ k => exact b.1

theorem Bound.mono (b : Bound k r f g) (hj : j ≤ k) (hrs : r ≤ s) : Bound j s f g := by
  induction j generalizing k F with
  | zero => exact fun x => (b.val x).trans hrs
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => exact ⟨fun x => (b.val x).trans hrs, ih b.2 (Nat.le_of_succ_le_succ hj)⟩

theorem Bound.symm (b : Bound k r f g) : Bound k r g f := by
  have v : ∀ x, dist (g x) (f x) ≤ r := fun x => (dist_comm _ _).le.trans (b.val x)
  induction k generalizing F with
  | zero => exact v
  | succ k ih =>
    exact ⟨v, ih b.2 (fun x => (dist_comm _ _).le.trans (Bound.val b.2 x))⟩

theorem Bound.trans (b : Bound k r f g) (c : Bound k s g h) : Bound k (r+s) f h := by
  induction k generalizing F with
  | zero => exact fun x => (dist_triangle _ _ _).trans (add_le_add (b.val x) (c.val x))
  | succ k ih =>
    exact ⟨fun x => (dist_triangle _ _ _).trans (add_le_add (b.val x) (c.val x)), ih b.2 c.2⟩

omit [NormedSpace ℝ F] in
private theorem global_tube {a : ℝ} {u : ℝ → V → F} {w : Lattice → F}
    (hc : Continuous (uncurry u)) (he : ∀ t x z, u t (x + vec z) = u t x + w z)
    (hr : 0 < r) : ∀ᶠ t in 𝓝 a, ∀ x, dist (u t x) (u a x) ≤ r := by
  let K := Icc (0 : V) ((1,1) : V)
  let U := {p : ℝ × V | dist (u p.1 p.2) (u a p.2) < r}
  have hopen : IsOpen U := isOpen_lt
    (hc.dist (hc.comp (continuous_const.prodMk continuous_snd))) continuous_const
  have hsub : ({a} : Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = a at ht
    simp [U, ht, hr]
  obtain ⟨A,B,ho,_,ha,hK,hAB⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc hopen hsub
  filter_upwards [ho.mem_nhds (ha (mem_singleton _))] with t ht x
  let y : V := (Int.fract x.1, Int.fract x.2)
  let z : Lattice := (⌊x.1⌋, ⌊x.2⌋)
  have hy : y ∈ K := ⟨⟨Int.fract_nonneg _, Int.fract_nonneg _⟩,
    ⟨(Int.fract_lt_one _).le, (Int.fract_lt_one _).le⟩⟩
  have hx : y + vec z = x := Prod.ext (Int.fract_add_floor _) (Int.fract_add_floor _)
  have hb : dist (u t y) (u a y) < r := hAB (show (t,y) ∈ A ×ˢ B from ⟨ht,hK hy⟩)
  rw [← hx, he, he, dist_add_right]
  exact hb.le

/-- Compactness of one fundamental square controls every order of every translate. -/
theorem parametric (k : ℕ) {a : ℝ} {u : ℝ → V → F} {w : Lattice → F}
    (hs : ContDiff ℝ ∞ (uncurry u)) (he : ∀ t x z, u t (x + vec z) = u t x + w z)
    (hr : 0 < r) : ∀ᶠ t in 𝓝 a, Bound k r (u t) (u a) := by
  induction k generalizing F with
  | zero => exact global_tube hs.continuous he hr
  | succ k ih =>
    have hs' : ContDiff ℝ ∞ (uncurry (fun t => fderiv ℝ (u t))) := by
      have hu : ContDiff ℝ ∞ (uncurry (fun p : ℝ × V => u p.1)) :=
        hs.comp (contDiff_fst.fst.prodMk contDiff_snd)
      exact hu.fderiv contDiff_snd ENat.coe_top_add_one.le
    have he' : ∀ t x z, fderiv ℝ (u t) (x + vec z) = fderiv ℝ (u t) x +
        (0 : V →L[ℝ] F) := by
      intro t x z
      rw [← fderiv_comp_add_right, show (fun y => u t (y + vec z)) =
        (fun y => u t y + w z) from funext fun y => he t y z, fderiv_add_const, add_zero]
    exact (global_tube hs.continuous he hr).and (ih (w := fun _ => 0) hs' he')

def tail (d : ℕ → ℝ) (n : ℕ) := ∑' i, d (i + n)

variable [CompleteSpace F] {d : ℕ → ℝ}

omit [NormedSpace ℝ F] in
theorem uniform_limit (u : ℕ → V → F) (hd : Summable d)
    (hb : ∀ n x, dist (u n x) (u (n+1) x) ≤ d n) :
    ∃ v, TendstoUniformly u v atTop ∧ ∀ n x, dist (u n x) (v x) ≤ tail d n := by
  have hc (x : V) : CauchySeq (fun n => u n x) :=
    cauchySeq_of_summable_dist (hd.of_nonneg_of_le (fun _ => dist_nonneg) (fun n => hb n x))
  choose v hv using fun x => cauchySeq_tendsto_of_complete (hc x)
  have ht (n : ℕ) (x : V) : dist (u n x) (v x) ≤ tail d n := by
    have h := dist_le_tsum_of_dist_le_of_tendsto d (fun i => hb i x) hd (hv x) n
    simpa only [tail, Nat.add_comm n] using h
  refine ⟨v, Metric.tendstoUniformly_iff.mpr ?_, ht⟩
  intro ε hε
  filter_upwards [(tendsto_sum_nat_add d).eventually (gt_mem_nhds hε)] with n hn x
  rw [dist_comm]
  exact (ht n x).trans_lt hn

/-- No smoothness of the limit is assumed. Even the derivative identities follow by
uniform convergence of the differentiated sequences. -/
theorem smooth_tails (k : ℕ) (u : ℕ → V → F) (hs : ∀ n, ContDiff ℝ ∞ (u n))
    (hd : Summable d) (hb : ∀ n, Bound k (d n) (u n) (u (n+1))) :
    ∃ v, TendstoUniformly u v atTop ∧ ContDiff ℝ k v ∧ ∀ n, Bound k (tail d n) (u n) v := by
  induction k generalizing F with
  | zero =>
    obtain ⟨v,hv,ht⟩ := uniform_limit u hd (fun n => (hb n).val)
    exact ⟨v,hv,contDiff_zero.mpr (hv.continuous
      (Eventually.frequently (Eventually.of_forall (fun n => (hs n).continuous)))), ht⟩
  | succ k ih =>
    obtain ⟨v,hv,ht⟩ := uniform_limit u hd (fun n => (hb n).val)
    obtain ⟨w,hw,hsw,htw⟩ := ih (fun n => fderiv ℝ (u n))
      (fun n => (contDiff_infty_iff_fderiv.mp (hs n)).2) (fun n => (hb n).2)
    have hw' := hasFDerivAt_of_tendstoUniformly hw
      (fun n x => ((contDiff_infty_iff_fderiv.mp (hs n)).1 x).hasFDerivAt) hv.tendsto_at
    have eq : fderiv ℝ v = w := funext fun x => (hw' x).fderiv
    refine ⟨v, hv, ?_, fun n => ⟨ht n, ?_⟩⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_fderiv, eq]
      exact ⟨fun x => (hw' x).differentiableAt, by simp, hsw⟩
    · rw [eq]
      exact htw n

theorem smooth_limit (u : ℕ → V → F) (hs : ∀ n, ContDiff ℝ ∞ (u n))
    (hd : Summable d) {K : ℕ → ℕ} (hm : Monotone K) (hK : ∀ i, i ≤ K i)
    (hb : ∀ n, Bound (K n) (d n) (u n) (u (n+1))) :
    ∃ v, TendstoUniformly u v atTop ∧ ContDiff ℝ ∞ v ∧ ∀ n, Bound (K n) (tail d n) (u n) v := by
  obtain ⟨v,hv,_⟩ := uniform_limit u hd (fun n => (hb n).val)
  have h (n : ℕ) : ContDiff ℝ (K n) v ∧ Bound (K n) (tail d n) (u n) v := by
    obtain ⟨w,hw,hsw,htw⟩ := smooth_tails (K n) (fun i => u (i+n)) (fun i => hs (i+n))
      ((summable_nat_add_iff n).mpr hd)
      (fun i => by
        rw [show i+1+n = i+n+1 by omega]
        exact (hb _).mono (hm (Nat.le_add_left _ _)) le_rfl)
    have e : w = v := funext fun x => tendsto_nhds_unique (hw.tendsto_at x)
      ((hv.tendsto_at x).comp (tendsto_add_atTop_nat n))
    rw [← e]
    exact ⟨hsw, by simpa only [tail, zero_add, add_zero] using htw 0⟩
  exact ⟨v,hv,contDiff_infty.mpr fun n => (h n).1.of_le (Nat.cast_le.mpr (hK n)),fun n => (h n).2⟩

end ToralAbC
