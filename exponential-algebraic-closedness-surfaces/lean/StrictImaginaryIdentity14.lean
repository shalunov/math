module
public import StrictAllBranches14
public import Mathlib.Analysis.Analytic.IsolatedZeros
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone

def imagScalar (t : ℝ) : ℂ := Complex.I * t

theorem imagScalar_dist (a b : ℝ) : dist (imagScalar a) (imagScalar b) = dist a b := by
  simp [imagScalar,dist_eq_norm,← mul_sub,← Complex.ofReal_sub]

theorem imag_line_identity {z : ℝ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (an : AnalyticOnNhd ℂ f (ball (imagScalar z) r))
    (zero : ∀ a ∈ ball z r, f (imagScalar a) = 0) :
    ∀ a ∈ ball (imagScalar z) r, f a = 0 := by
  have ct : Continuous imagScalar := by unfold imagScalar; fun_prop
  let h (t : ℝ) := imagScalar (z+t)
  have lim : Tendsto h (𝓝[>] 0) (𝓝 (imagScalar z)) := by
    have hc : Continuous h := by unfold h; exact ct.comp (show Continuous (fun t : ℝ => z+t) by fun_prop)
    simpa [h] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, z+t ∈ ball z r := by
    have ht : Tendsto (fun t : ℝ => z+t) (𝓝[>] 0) (𝓝 z) := by
      have H : Continuous (fun t : ℝ => z+t) := by fun_prop
      simpa using (H.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact ht.eventually (ball_mem_nhds z hr)
  have clos : imagScalar z ∈ closure ({y | f y = (fun _ : ℂ => (0:ℂ)) y} \ {imagScalar z}) := by
    apply mem_closure_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin,small] with t ht hs
    refine ⟨zero _ hs,?_⟩
    intro e
    have hz := mul_left_cancel₀ Complex.I_ne_zero (show Complex.I*((z+t:ℝ):ℂ) = Complex.I*(z:ℂ) from e)
    have tt := Complex.ofReal_injective hz
    exact (show 0 < t from ht).ne' (by linarith)
  exact an.eqOn_of_preconnected_of_mem_closure analyticOnNhd_const (convex_ball _ _).isPreconnected
    (mem_ball_self hr) clos

/-- A holomorphic function germ in two complex variables is fixed by its
values on the imaginary real plane, even though this plane has empty
complex interior. The proof uses one-variable uniqueness twice. -/
theorem imaginary_identity_germ (v : Fin 2 → ℝ) {f : Vec 2 → ℂ} (an : AnalyticAt ℂ f (imaginaryBase v))
    (vanish : ∀ᶠ t in 𝓝 v, f (imaginaryBase t) = 0) :
    f =ᶠ[𝓝 (imaginaryBase v)] (fun _ => (0:ℂ)) := by
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp an.eventually_analyticAt
  obtain ⟨b,hb,hv⟩ := Metric.mem_nhds_iff.mp vanish
  let e := min r b
  have ep : 0 < e := lt_min hr hb
  let U (i : Fin 2) := ball (imagScalar (v i)) e
  let T (i : Fin 2) := ball (v i) e
  have ins {z w : ℂ} (h0 : z ∈ U 0) (h1 : w ∈ U 1) : ![z,w] ∈ ball (imaginaryBase v) r := by
    apply (dist_pi_lt_iff hr).mpr
    intro j
    fin_cases j
    · exact lt_of_lt_of_le h0 (min_le_left _ _)
    · exact lt_of_lt_of_le h1 (min_le_left _ _)
  have reals {s t : ℝ} (h0 : s ∈ T 0) (h1 : t ∈ T 1) : f ![imagScalar s,imagScalar t] = 0 := by
    have hi : ![s,t] ∈ ball v b := by
      apply (dist_pi_lt_iff hb).mpr
      intro j
      fin_cases j
      · exact lt_of_lt_of_le h0 (min_le_right _ _)
      · exact lt_of_lt_of_le h1 (min_le_right _ _)
    have equal : imaginaryBase ![s,t] = ![imagScalar s,imagScalar t] := by funext i; fin_cases i <;> rfl
    exact equal ▸ hv hi
  have hT {t : ℝ} {i : Fin 2} (ht : t ∈ T i) : imagScalar t ∈ U i := by
    change dist _ _ < e
    rwa [imagScalar_dist]
  have first (t) (ht : t ∈ T 1) : ∀ z ∈ U 0, f ![z,imagScalar t] = 0 := by
    apply imag_line_identity ep
    · intro z hz
      apply (ha (ins hz (hT ht))).comp (f := fun a : ℂ => ![a,imagScalar t])
      apply AnalyticAt.pi
      intro i
      fin_cases i
      · exact analyticAt_id
      · exact analyticAt_const
    · exact fun s hs => reals hs ht
  have both (z) (hz : z ∈ U 0) : ∀ w ∈ U 1, f ![z,w] = 0 := by
    apply imag_line_identity ep
    · intro w hw
      apply (ha (ins hz hw)).comp (f := fun a : ℂ => ![z,a])
      apply AnalyticAt.pi
      intro i
      fin_cases i
      · exact analyticAt_const
      · exact analyticAt_id
    · exact fun t ht => first t ht z hz
  filter_upwards [ball_mem_nhds (imaginaryBase v) ep] with y hy
  have H := (dist_pi_lt_iff ep).mp hy
  have ey : ![y 0,y 1] = y := by funext i; fin_cases i <;> rfl
  exact ey ▸ both (y 0) (H 0) (y 1) (H 1)

end EAC.ResultI.StrictCone
end
