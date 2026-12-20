module
public import Mathlib.Analysis.Calculus.Darboux
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import SKConditionalBranch

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
namespace SK.ScalarCascade

def scalarPotential (S : ℝ→ℝ) (r : ℝ) : ℝ :=
  ∫ t in r..1, S t-t

theorem potential_deriv {S : ℝ→ℝ} (hS : Continuous S) (r : ℝ) :
    HasDerivAt (scalarPotential S) (r-S r) r := by
  have h : Continuous (fun t : ℝ=>S t-t) := hS.sub continuous_id
  change HasDerivAt (fun u : ℝ=>∫ t in u..1,S t-t) (r-S r) r
  rw [← neg_sub]
  exact integral_hasDerivAt_left (h.intervalIntegrable r 1)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private theorem interval_right_tangent {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    1-q ∈ posTangentConeAt (Icc (0:ℝ) 1) q :=
  sub_mem_posTangentConeAt_of_segment_subset
    (segment_eq_Icc hq.2 ▸ Icc_subset_Icc_left hq.1)

private theorem interval_left_tangent {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    0-q ∈ posTangentConeAt (Icc (0:ℝ) 1) q :=
  sub_mem_posTangentConeAt_of_segment_subset (by
    rw [segment_symm,segment_eq_Icc hq.1]
    exact Icc_subset_Icc_right hq.2)

/-- Optimizer contact lemma for the actual one-dimensional potential
    in R102 Ch4: if the endpoint minimization has been established,
    the top is strictly below one and S(q)=q, including q=0. -/
theorem contact_minimum {S : ℝ→ℝ} (hS : Continuous S)
    (h0 : 0≤S 0) (h1 : S 1<1) {q : ℝ} (hq : q∈Icc (0:ℝ) 1)
    (hmin : IsMinOn (scalarPotential S) (Icc (0:ℝ) 1) q) :
    q<1 ∧ S q=q := by
  have hD := (potential_deriv hS q).hasFDerivAt.hasFDerivWithinAt (s:=Icc (0:ℝ) 1)
  have hR0 := hmin.localize.hasFDerivWithinAt_nonneg hD (interval_right_tangent hq)
  have hL0 := hmin.localize.hasFDerivWithinAt_nonneg hD (interval_left_tangent hq)
  have hR : 0≤(1-q)*(q-S q) := by
    change 0≤(1-q) • (q-S q) at hR0
    exact hR0
  have hL : 0≤(0-q)*(q-S q) := by
    change 0≤(0-q) • (q-S q) at hL0
    exact hL0
  have ht : q<1 := by
    rcases hq.2.eq_or_lt with e|e
    · subst q
      simp only [zero_sub,neg_mul,one_mul,neg_nonneg] at hL
      linarith
    · exact e
  have hU : S q≤q := sub_nonneg.mp (nonneg_of_mul_nonneg_right hR (sub_pos.mpr ht))
  have hD : q≤S q := by
    rcases hq.1.eq_or_lt with e|e
    · subst q
      exact h0
    · have hN : 0 ≤ q*(S q-q) := by linarith only [hL,
        show (0-q)*(q-S q)=q*(S q-q) by ring]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hN e)
  exact ⟨ht,le_antisymm hU hD⟩

/-- A strict right response slope larger than one creates a genuine
    lower scalar competitor, not merely a failure of a PDE estimate.
    The right derivative suffices even at the bottom endpoint. -/
theorem contact_right_slope {S : ℝ→ℝ} (hS : Continuous S) {q k : ℝ}
    (hq : 0≤q) (hql : q<1) (hEq : S q=q)
    (hmin : IsMinOn (scalarPotential S) (Icc (0:ℝ) 1) q)
    (hd : HasDerivWithinAt S k (Ioi q) q) : k≤1 := by
  by_contra! hk
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s:=Ioi q) (by simp)).1 hd
  have hs : ∀ᶠ z in 𝓝[>] q, z<S z := by
    filter_upwards [ht.eventually (Ioi_mem_nhds hk),eventually_mem_nhdsWithin] with z hz hzq
    have hpos : 0<z-q := sub_pos.mpr hzq
    change 1 < (z-q)⁻¹ * (S z-S q) at hz
    rw [hEq,← div_eq_inv_mul] at hz
    have hz1 : 1<(S z-q)/(z-q) := hz
    linarith [(lt_div_iff₀ hpos).mp hz1]
  rw [eventually_nhdsWithin_iff] at hs
  obtain ⟨ε,hε,hεb⟩ := Metric.eventually_nhds_iff.mp hs
  let d := min (ε/2) ((1-q)/2)
  have hd0 : 0<d := lt_min (half_pos hε) (half_pos (sub_pos.mpr hql))
  let r := q+d
  have hqr : q<r := lt_add_of_pos_right _ hd0
  have hr1 : r≤1 := by
    have hh : d≤(1-q)/2 := min_le_right _ _
    unfold r
    linarith
  have hsr (z : ℝ) (hz : z∈Ioo q r) : z<S z := by
    apply hεb
    · rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hz.1)]
      have hh : d≤ε/2 := min_le_left _ _
      have hh2 : z<q+d := hz.2
      linarith
    · exact hz.1
  have ha : StrictAntiOn (scalarPotential S) (Icc q r) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc q r)
      (fun p _=>(potential_deriv hS p).continuousAt.continuousWithinAt) ?_
    intro z hz
    rw [interior_Icc] at hz
    rw [(potential_deriv hS z).deriv]
    exact sub_neg.mpr (hsr z hz)
  have hComp := ha (left_mem_Icc.mpr hqr.le) (right_mem_Icc.mpr hqr.le) hqr
  exact hComp.not_ge (hmin (show r ∈ Icc (0:ℝ) 1 from ⟨hq.trans hqr.le,hr1⟩))

/-- A left-accumulation of actual contacts forces derivative one.
    This uses ordinary uniqueness on the accumulating side, not
    any unsupported assertion about the scalar overlap support. -/
theorem accumulated_contact_slope {S : ℝ→ℝ} {T : Set ℝ} {q k : ℝ}
    (hU : UniqueDiffWithinAt ℝ T q) (he : S q=q)
    (hs : ∀ t∈T,S t=t) (hd : HasDerivWithinAt S k T q) : k=1 := by
  have hi : HasDerivWithinAt S 1 T q := by
    apply ((hasDerivAt_id q).hasDerivWithinAt (s:=T)).congr
    · intro t ht
      exact hs t ht
    · exact he
  exact (hd.derivWithin hU).symm.trans (hi.derivWithin hU)

end SK.ScalarCascade
end
end
#print axioms SK.ScalarCascade.contact_minimum
#print axioms SK.ScalarCascade.contact_right_slope
#print axioms SK.ScalarCascade.accumulated_contact_slope
