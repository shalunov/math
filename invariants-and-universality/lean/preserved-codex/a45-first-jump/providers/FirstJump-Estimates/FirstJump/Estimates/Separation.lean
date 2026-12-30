import FirstJump.Estimates.Limit
import FirstJump.Estimates.Prefix

/-! Uniform rejection of all matching selectors. The comparison is between
two unrestricted finite-depth averages until the last normalization. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

variable {s : Schedule} {P : Set Pair} {T : Tape → Tape → Tape}
  {I : Set Tape} {c A : ℝ≥0∞} {q : Selector} {w z : Tape}

theorem separation_bound {H : Field} {n : ℕ} (h : Row s H)
    (hn : ∀ a, 0 ≤ᵐ[ν] H a) (hb : ∀ a, (∫ y, |H a y| ∂ν) ≤ half n)
    (ht : Marginal T I c) (hp : IsClopen P) (hw : w ∈ I) (hz : z ∈ I)
    (hA : A ≠ ∞) (hj : μ.map (fun r => (T r w, T r z)) ≤ A • ν)
    (hm : q.Matches T z) (x : Tape) (D : ℕ) :
    0 ≤ S s T P H q x w ∧ S s T P H q x w ≤
      (A.toReal / ν.real P) * ((s.vertices D).card * half n + 2 * half D) := by
  have hf := ht.meas _ hw
  have hl := Selector.joint prefix_mass hf (ht.meas _ hz) hm hj
  let F (d : ℕ) := raw q univ (fun r => T r w) (s.v d x) H
  have hstep (d : ℕ) (_ : d ≥ D) : |F (d+1) - F d| ≤ A.toReal * half d :=
    h.step isClopen_univ hA hf hl (settled_univ d) x
  have start : |F D| ≤ A.toReal * ((s.vertices D).card * half n) :=
    raw_start hA hf hl (s.stage D) h.integrable hb x
  have drop (d : ℕ) := raw_drop hp.isClosed.measurableSet hA hf hl (s.stage d) h.integrable hn x
  have lim := (h.raw_uniform ht hp q).tendsto_at (x,⟨w,hw⟩)
  constructor
  · exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (ge_of_tendsto lim (Eventually.of_forall fun d => (drop d).1))
  · have up : limUnder atTop (fun d => raw q P (fun r => T r w) (s.v d x) H) ≤
        A.toReal * ((s.vertices D).card * half n + 2 * half D) := by
      apply le_of_tendsto lim
      filter_upwards [eventually_ge_atTop D] with d hd
      refine (drop d).2.trans ?_
      change F d ≤ _
      have tail := geometric_tail ENNReal.toReal_nonneg D hstep hd
      rw [Real.dist_eq] at tail
      linarith only [le_trans (le_abs_self _) start, le_trans (le_abs_self _) tail]
    unfold S
    refine (mul_le_mul_of_nonneg_left up (inv_nonneg.mpr measureReal_nonneg)).trans_eq ?_
    rw [div_eq_mul_inv]
    ring

structure Rows (s : Schedule) (H : ℕ → Field) : Prop where
  row : ∀ n, 1 ≤ n → Row s (H n)
  nonneg : ∀ n, 1 ≤ n → ∀ a, 0 ≤ᵐ[ν] H n a
  small : ∀ n, 1 ≤ n → ∀ a, (∫ y, |H n a y| ∂ν) ≤ half n

variable {H : ℕ → Field}

/-- First fix D, and only then n. Neither choice depends on a selector. -/
theorem separate_all (h : Rows s H)
    (ht : Marginal T I c) (hp : IsClopen P) (hw : w ∈ I) (hz : z ∈ I)
    (hA : A ≠ ∞) (hj : μ.map (fun r => (T r w, T r z)) ≤ A • ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x q, q.Matches T z → S s T P (H n) q x w ∈ Ico (0 : ℝ) ε := by
  let K := A.toReal / ν.real P
  have t : Tendsto (fun D => K * (2 * half D)) atTop (𝓝 0) := by
    simpa using (half_zero.const_mul 2).const_mul K
  obtain ⟨D,hD⟩ := (t.eventually (gt_mem_nhds hε)).exists
  have t' : Tendsto (fun n => K * ((s.vertices D).card * half n + 2 * half D)) atTop
      (𝓝 (K * (2 * half D))) := by
    simpa using ((half_zero.const_mul ((s.vertices D).card : ℝ)).add_const (2 * half D)).const_mul K
  filter_upwards [eventually_ge_atTop 1, t'.eventually (gt_mem_nhds hD)] with n hn he
  intro x q hm
  have b := separation_bound (h.row n hn) (h.nonneg n hn) (h.small n hn)
    ht hp hw hz hA hj hm x D
  exact ⟨b.1,b.2.trans_lt he⟩

/-- Lemma "separate", with the supremum over all finite tables. -/
theorem separate (h : Rows s H)
    (ht : Marginal T I c) (hp : IsClopen P) (hw : w ∈ I) (hz : z ∈ I)
    (hA : A ≠ ∞) (hj : μ.map (fun r => (T r w, T r z)) ≤ A • ν) (x : Tape) :
    Tendsto (fun n => sSup {b : ℝ | ∃ q : Selector, q.Matches T z ∧ S s T P (H n) q x w = b})
      atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun ε hε => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine ha.trans_le (Real.sSup_nonneg ?_)
    rintro _ ⟨q,hm,rfl⟩
    exact (separation_bound (h.row n hn) (h.nonneg n hn) (h.small n hn)
      ht hp hw hz hA hj hm x 0).1
  · filter_upwards [separate_all h ht hp hw hz hA hj (div_pos hε (zero_lt_two : (0:ℝ) < 2))]
      with n hn
    refine lt_of_le_of_lt (csSup_le ?_ ?_) (half_lt_self hε)
    · let q₀ : Selector := ⟨0,0,fun _ => none⟩
      exact ⟨_,q₀,Eventually.of_forall (fun _ => Or.inl rfl),rfl⟩
    · rintro _ ⟨q,hm,rfl⟩
      exact (hn x q hm).2.le

end FirstJump.Estimates
