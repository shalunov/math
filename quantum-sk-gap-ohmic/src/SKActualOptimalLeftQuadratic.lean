module
public import SKLeftResponse

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped RealInnerProductSpace
namespace SK

variable {Γ β : ℝ} {D Y : Kern} {t : ℝ}

/-- Arbitrarily close weaker amplitudes have genuine optimizers for
which the squared actual field displacement is arbitrarily small
compared with the amplitude decrement. This does not posit a branch
on an interval or a nearby normalized one-ring fixed point. -/
def ActualLeftFieldQuadratic (Γ β : ℝ) (D : Kern) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ t in 𝓝[<] (1:ℝ),
    ∃ Y ∈ ampCenters Γ β t,
      ‖ringField β t Y-ringField β 1 D‖^2 ≤ ε*(1-t)

theorem actual_left_field_quadratic_of_lipschitz {M : ℝ}
    (h : ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ Y ∈ ampCenters Γ β t, ‖Y-D‖ ≤ M*|t-1|) :
    ActualLeftFieldQuadratic Γ β D := by
  let R := β^2/2*M+β^2*‖D‖
  have hs : Tendsto (fun t : ℝ => 1-t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa using (((tendsto_id (x:=𝓝 (1:ℝ))).const_sub 1).mono_left
      (nhdsWithin_le_nhds (s:=Set.Iio 1)))
  have hp : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  intro ε he
  have hsmall := (hs.const_mul (R^2)).eventually (gt_mem_nhds (show R^2*0<ε by simpa using he))
  refine (h.and_eventually (hp.and (eventually_mem_nhdsWithin.and hsmall))).mono ?_
  rintro t ⟨⟨Y,y,q⟩,ht,ht1,w⟩
  change t<1 at ht1
  change R^2*(1-t)<ε at w
  have hf := field_lip β ht ht1 q
  have hh := pow_le_pow_left₀ (norm_nonneg _) hf 2
  change ‖ringField β t Y-ringField β 1 D‖^2 ≤ (R*(1-t))^2 at hh
  refine ⟨Y,y,hh.trans ?_⟩
  have i := mul_le_mul_of_nonneg_right w.le (sub_nonneg.mpr ht1.le)
  calc
    (R*(1-t))^2 = (R^2*(1-t))*(1-t) := by ring
    _ ≤ ε*(1-t) := i

/-- Base contact plus a genuine weaker-amplitude optimizer bounds the
left pressure secant with its own exact squared field error. -/
theorem contact_secant_with_self_error (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (hl : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    (ht : 0 < t) (ht1 : t < 1) (y : Y ∈ ampCenters Γ β t)
    (u : ‖ringField β t Y-ringField β 1 D‖ ≤ 1) :
    slope (circleScale β) 1 t * ‖D‖^2 -
      2*(‖ringField β t Y-ringField β 1 D‖^2/(1-t)) ≤ slope (ampLimit Γ β) 1 t := by
  have z := tangent_ceiling hg hb d hl u
  have f := amplitude_upper hg hb ht y
  have w := mul_nonneg (show 0 ≤ circleScale β t by unfold circleScale; positivity)
    (sq_nonneg ‖Y-D‖)
  rw [norm_sub_sq_real] at w
  rw [inner_sub_left,show inner ℝ (ringField β t Y) D =
      2*circleScale β t*inner ℝ Y D from real_inner_smul_left ..,
    show inner ℝ (ringField β 1 D) D = 2*circleScale β 1 * ‖D‖^2 by
      rw [ringField,real_inner_smul_left,real_inner_self_eq_norm_sq]] at z
  have H : (circleScale β 1-circleScale β t)*‖D‖^2 -
      2*‖ringField β t Y-ringField β 1 D‖^2 ≤
        ampLimit Γ β 1-ampLimit Γ β t := by
    rw [amp_one hg hb d]
    linarith
  rw [slope_comm (circleScale β) 1 t, slope_comm (ampLimit Γ β) 1 t,
    slope_def_field, slope_def_field, div_mul_eq_mul_div,
    ← mul_div_assoc (2:ℝ) (‖ringField β t Y-ringField β 1 D‖^2) (1-t), ← sub_div]
  exact div_le_div_of_nonneg_right H (sub_nonneg.mpr ht1.le)

def ExactSharpLeft (Γ β : ℝ) (D : Kern) : Prop :=
  ∀ x : ℝ, x < β^2/2*‖D‖^2 → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    x < slope (ampLimit Γ β) 1 t

theorem left_secants_of_optimal_field_quadratic (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (hl : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    (h : ActualLeftFieldQuadratic Γ β D) : ExactSharpLeft Γ β D := by
  intro x hx
  let A := β^2/2*‖D‖^2
  let ε := (A-x)/4
  have he : 0 < ε := by unfold ε A; linarith
  have hs : Tendsto (fun t : ℝ => 1-t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa using (((tendsto_id (x:=𝓝 (1:ℝ))).const_sub 1).mono_left
      (nhdsWithin_le_nhds (s:=Set.Iio 1)))
  have hp : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  have hw := (hs.const_mul ε).eventually (gt_mem_nhds (by simp : ε*0 < 1))
  have hk : x+2*ε < A := by unfold ε A; linarith
  have hj := ((scale_deriv β).tendsto_slope.mono_left (nhdsLT_le_nhdsNE (1:ℝ))).mul_const (‖D‖^2)
  have hr := hj.eventually (lt_mem_nhds hk)
  obtain ⟨t,⟨Y,y,q⟩,ht,ht1,z,s⟩ := ((h ε he).and_eventually
    (hp.and (eventually_mem_nhdsWithin.and (hw.and hr)))).exists
  change t < 1 at ht1
  change ε*(1-t)<1 at z
  change x+2*ε < slope (circleScale β) 1 t*‖D‖^2 at s
  have ad : ‖ringField β t Y-ringField β 1 D‖ ≤ 1 := by
    nlinarith [sq_nonneg (‖ringField β t Y-ringField β 1 D‖-1)]
  have r := contact_secant_with_self_error hg hb d hl ht ht1 y ad
  have j := (div_le_iff₀ (sub_pos.mpr ht1)).2 q
  exact ⟨t,ht,ht1,by linarith⟩

theorem sharp_left_actual_norm_difference (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : ExactSharpLeft Γ β D) : ∀ x : ℝ, x < ‖D‖^2 → ∀ᶠ n in atTop,
      x < diagonalMoment Γ β n - pairMoment Γ β 1 n := by
  intro x hx
  have p : 0 < β^2/2 := by positivity
  obtain ⟨t,a,b,q⟩ := h _ (mul_lt_mul_of_pos_left hx p)
  filter_upwards [eventually_gt_atTop 0,(amp_slope_limit hg hb a b.ne).eventually
    (lt_mem_nhds q)] with n hn j
  change β^2/2*x < slope (ampPress n Γ β) 1 t at j
  rw [slope_comm] at j
  have r := j.trans_le ((amp_convex hg hb n).slope_le_deriv (Set.mem_univ _) (Set.mem_univ _)
    b (amplitude_derivative hg hb hn 1).differentiableAt)
  rw [(amplitude_derivative hg hb hn 1).deriv,mul_one,one_sameMoment] at r
  exact (mul_lt_mul_iff_right₀ p).mp r

theorem exact_sharp_left_moment_floor (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : ExactSharpLeft Γ β D) : MomentFloor Γ β D := by
  intro x hx
  filter_upwards [sharp_left_actual_norm_difference hg hb h x hx] with n hn
  exact hn.trans_le (sub_le_self _ (pair_nonnegative Γ β 1 n))

theorem exact_sharp_left_pair (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : ExactSharpLeft Γ β D) (u : UpperProbes hg hb D) :
    Tendsto (pairMoment Γ β 1) atTop (𝓝 0) ∧
    Tendsto (diagonalMoment Γ β) atTop (𝓝 (‖D‖^2)) := by
  have m := moment_sandwich u (exact_sharp_left_moment_floor hg hb h)
  refine ⟨tendsto_order.mpr ⟨fun a ha =>
    Eventually.of_forall fun n => ha.trans_le (pair_nonnegative Γ β 1 n),fun b hb' => ?_⟩,m⟩
  filter_upwards [sharp_left_actual_norm_difference hg hb h (‖D‖^2-b/2) (by linarith),
    m.eventually (gt_mem_nhds (show ‖D‖^2 < ‖D‖^2+b/2 by linarith))] with n x y
  linarith

end SK
end
end
#print axioms SK.actual_left_field_quadratic_of_lipschitz
#print axioms SK.contact_secant_with_self_error
#print axioms SK.left_secants_of_optimal_field_quadratic
#print axioms SK.sharp_left_actual_norm_difference
#print axioms SK.exact_sharp_left_moment_floor
#print axioms SK.exact_sharp_left_pair
