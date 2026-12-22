module

public import QuotaFinite
public import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.SMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact finite rational tests for arbitrary simultaneous compact quota systems. -/

public section

open scoped BigOperators Classical
open Set

namespace InvariantsUniversality.Transport.Quotas

variable {S J : Type*} [TopologicalSpace S]

/-- Weighted finite test of a quota vector. -/
@[expose] noncomputable def quotaWeight (r : J →₀ ℚ) (a : J → ℝ) : ℝ :=
  r.sum fun j q => q • a j

/-- Rational total weight. -/
@[expose] noncomputable def quotaMass (r : J →₀ ℚ) : ℚ := r.sum fun _ q => q

theorem quotaWeight_mono {r : J →₀ ℚ} (hr : ∀ j, 0 ≤ r j)
    {a b : J → ℝ} (h : ∀ j, a j ≤ b j) : quotaWeight r a ≤ quotaWeight r b := by
  unfold quotaWeight Finsupp.sum
  exact Finset.sum_le_sum fun j _ => by
    simp only [Rat.smul_def]
    exact mul_le_mul_of_nonneg_left (h j) (Rat.cast_nonneg.mpr (hr j))

/-- Scale a finite rational weight vector without changing its index type. -/
@[expose] noncomputable def quotaScale (q : ℚ) (r : J →₀ ℚ) : J →₀ ℚ :=
  r.mapRange (q * ·) (mul_zero q)

theorem quotaWeight_scale (q : ℚ) (r : J →₀ ℚ) (a : J → ℝ) :
    quotaWeight (quotaScale q r) a = (q : ℝ) * quotaWeight r a := by
  rw [quotaWeight, quotaScale, Finsupp.sum_mapRange_index (h := fun j (s : ℚ) => s • a j) (fun j => zero_smul ℚ (a j))]
  simp only [quotaWeight, Finsupp.sum, Rat.smul_def, Rat.cast_mul, Finset.mul_sum, mul_assoc]

theorem quotaMass_scale (q : ℚ) (r : J →₀ ℚ) :
    quotaMass (quotaScale q r) = q * quotaMass r := by
  rw [quotaMass, quotaScale, Finsupp.sum_mapRange_index (fun _ => rfl)]
  simp only [quotaMass, Finsupp.sum, Finset.mul_sum]

private theorem quotaMass_pos (r : J →₀ ℚ) (hr : ∀ j, 0 ≤ r j) (hn : r ≠ 0) :
    0 < quotaMass r := by
  unfold quotaMass Finsupp.sum
  refine Finset.sum_pos (fun i hi => (hr i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm) ?_
  exact Finsupp.support_nonempty_iff.mpr hn

private theorem upperSemicontinuous_nonnegative_mul (g : S → ℝ)
    (hg : UpperSemicontinuous g) (a : ℝ) (ha : 0 ≤ a) :
    UpperSemicontinuous (fun x => a * g x) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simpa using (upperSemicontinuous_const : UpperSemicontinuous (fun _ : S => (0 : ℝ)))
  · rw [upperSemicontinuous_iff_IsClosed_hypograph]
    have H := hg.IsClosed_hypograph.preimage (continuous_fst.prodMk (continuous_snd.div_const a))
    convert H using 1
    ext x
    change x.2 ≤ a * g x.1 ↔ x.2 / a ≤ g x.1
    rw [div_le_iff₀ h, mul_comm]

private theorem finite_sum_usc {o : J → S → ℝ} (r : Finset J)
    (h : ∀ j ∈ r, UpperSemicontinuous (o j)) :
    UpperSemicontinuous (fun x => ∑ j ∈ r, o j x) := by
  induction r using Finset.induction_on with
  | empty => simpa using (upperSemicontinuous_const :
      UpperSemicontinuous (fun _ : S => (0 : ℝ)))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem quotaWeight_usc (g : J → S → ℝ) (h : ∀ j, UpperSemicontinuous (g j))
    (r : J →₀ ℚ) (hr : ∀ j, 0 ≤ r j) :
    UpperSemicontinuous (fun x => quotaWeight r (fun j => g j x)) := by
  simp only [quotaWeight, Finsupp.sum, Rat.smul_def]
  exact finite_sum_usc _ fun j _ => upperSemicontinuous_nonnegative_mul (g j) (h j) _
    (Rat.cast_nonneg.mpr (hr j))

/-- All the quota constraints, as one closed set. -/
@[expose] def quotaFeasibleSet (g : J → S → ℝ) (c : J → ℝ) : Set S :=
  {x | ∀ j, c j ≤ g j x}

private theorem quotaLevel_closed (g : S → ℝ) (c : ℝ) (hg : UpperSemicontinuous g) :
    IsClosed {x | c ≤ g x} := by
  convert (hg.isOpen_preimage c).isClosed_compl using 1
  ext x
  simp [not_lt]

theorem quotaFeasibleSet_closed (g : J → S → ℝ) (c : J → ℝ)
    (hg : ∀ j, UpperSemicontinuous (g j)) : IsClosed (quotaFeasibleSet g c) := by
  have heq : quotaFeasibleSet g c = ⋂ j, {x | c j ≤ g j x} := by
    ext x
    simp only [quotaFeasibleSet, Set.mem_ofPred_eq, mem_iInter]
  rw [heq]
  exact isClosed_iInter fun j => quotaLevel_closed (g j) (c j) (hg j)

variable [Nonempty S] [CompactSpace S]

/-- Compactness gives exact simultaneous feasibility for arbitrary many quotas. -/
theorem compact_quotas_iff_rational_tests
    (g : J → S → ℝ) (c : J → ℝ) (hg : ∀ j, UpperSemicontinuous (g j)) (hmix : JointQuotaMix g) :
    (∃ x : S, ∀ j, c j ≤ g j x) ↔
      ∀ r : J →₀ ℚ, (∀ j, 0 ≤ r j) → ∃ x : S, quotaWeight r c ≤ quotaWeight r (fun j => g j x) := by
  classical
  constructor
  · rintro ⟨x,hx⟩ r hr
    exact ⟨x,quotaWeight_mono hr hx⟩
  · intro htest
    let C : J → Set S := fun j => {x | c j ≤ g j x}
    have hfin (s : Finset J) : ∃ x : S, ∀ j : ↥s, c j ≤ g j x := by
      by_contra hbad
      obtain ⟨q,hq,hcontra⟩ := finite_rational_quota_separation
        (fun j : ↥s => g j) (fun j : ↥s => c j) (fun j => hg j)
        (fun x y a b ha hb hab => (hmix x y a b ha hb hab).imp fun z hz j => hz j) hbad
      let r : J →₀ ℚ := Finsupp.indicator s fun j hj => q ⟨j,hj⟩
      have hr (j : J) : 0 ≤ r j := by
        by_cases hj : j ∈ s
        · simp only [r, Finsupp.indicator_of_mem hj]
          exact hq _
        · simp [r, Finsupp.indicator_of_notMem hj]
      have heq (v : J → ℝ) : quotaWeight r v = ∑ j : ↥s, (q j : ℝ) * v j := by
        change (Finsupp.indicator s fun j hj => q ⟨j,hj⟩).sum (fun j q' => q' • v j) = _
        rw [Finsupp.sum_indicator_index_eq_sum_attach _ (h := fun j (s : ℚ) => s • v j)
          (fun j _ => zero_smul ℚ (v j))]
        simp only [Rat.smul_def, Finset.univ_eq_attach]
      obtain ⟨x,hx⟩ := htest r hr
      rw [heq, heq] at hx
      exact (hcontra x).not_ge hx
    obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty C
      (fun j => quotaLevel_closed (g j) (c j) (hg j)) (fun s => by
        obtain ⟨x,hx⟩ := hfin s
        refine ⟨x,mem_univ _,mem_iInter.mpr fun j => mem_iInter.mpr fun hj => ?_⟩
        exact hx ⟨j,hj⟩)
    exact ⟨x,fun j => mem_iInter.mp hx j⟩

/-- Exact feasibility with the book's normalized rational probability-vector tests. -/
theorem compact_quotas_iff_rational_probability_tests
    (g : J → S → ℝ) (c : J → ℝ) (hg : ∀ j, UpperSemicontinuous (g j)) (hmix : JointQuotaMix g) :
    (∃ x : S, ∀ j, c j ≤ g j x) ↔
      ∀ r : J →₀ ℚ, (∀ j, 0 ≤ r j) → quotaMass r = 1 →
        ∃ x : S, quotaWeight r c ≤ quotaWeight r (fun j => g j x) := by
  rw [compact_quotas_iff_rational_tests g c hg hmix]
  refine ⟨fun h r hr _ => h r hr, fun h r hr => ?_⟩
  by_cases hn : r = 0
  · subst r
    exact ⟨Classical.choice ‹Nonempty S›, by simp [quotaWeight]⟩
  · have hm := quotaMass_pos r hr hn
    have hpos : 0 < (quotaMass r)⁻¹ := inv_pos.mpr hm
    have hq (j : J) : 0 ≤ (quotaScale (quotaMass r)⁻¹ r) j := by
      change 0 ≤ (quotaMass r)⁻¹ * r j
      exact mul_nonneg hpos.le (hr j)
    have hs : quotaMass (quotaScale (quotaMass r)⁻¹ r) = 1 := by
      rw [quotaMass_scale, inv_mul_cancel₀ hm.ne']
    obtain ⟨x,hx⟩ := h _ hq hs
    simp only [quotaWeight_scale] at hx
    exact ⟨x, le_of_mul_le_mul_left hx (Rat.cast_pos.mpr hpos)⟩

/-- The support value, attained for upper semicontinuous functions. -/
@[expose] noncomputable def quotaSupport (u : S → ℝ) : ℝ := sSup (range u)

theorem quotaSupport_attained (u : S → ℝ) (hu : UpperSemicontinuous u) :
    ∃ x : S, u x = quotaSupport u ∧ ∀ y : S, u y ≤ quotaSupport u := by
  obtain ⟨x,_,hx⟩ := (hu.upperSemicontinuousOn (univ : Set S)).exists_isMaxOn univ_nonempty isCompact_univ
  have hM : IsGreatest (range u) (u x) := ⟨mem_range_self x, by
    rintro _ ⟨y,rfl⟩
    exact hx (mem_univ y)⟩
  have hval : quotaSupport u = u x := hM.csSup_eq
  exact ⟨x,hval.symm,fun y => hval ▸ hM.2 (mem_range_self y)⟩

/-- The normalized finite tests in their printed support-function form. -/
theorem compact_quotas_iff_rational_support_tests
    (g : J → S → ℝ) (c : J → ℝ) (hg : ∀ j, UpperSemicontinuous (g j)) (hmix : JointQuotaMix g) :
    (∃ x : S, ∀ j, c j ≤ g j x) ↔
      ∀ r : J →₀ ℚ, (∀ j, 0 ≤ r j) → quotaMass r = 1 →
        quotaWeight r c ≤ quotaSupport (fun x => quotaWeight r (fun j => g j x)) := by
  rw [compact_quotas_iff_rational_probability_tests g c hg hmix]
  constructor
  · intro h r hr hs
    obtain ⟨x,hx⟩ := h r hr hs
    obtain ⟨_,_,hu⟩ := quotaSupport_attained _ (quotaWeight_usc g hg r hr)
    exact hx.trans (hu x)
  · intro h r hr hs
    obtain ⟨x,hx,_⟩ := quotaSupport_attained _ (quotaWeight_usc g hg r hr)
    exact ⟨x,(h r hr hs).trans_eq hx.symm⟩

end InvariantsUniversality.Transport.Quotas

