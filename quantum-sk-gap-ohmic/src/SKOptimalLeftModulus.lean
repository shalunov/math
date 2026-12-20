module
public import SKActualOptimalLeftQuadratic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace SK

variable {Γ β : ℝ} {D Y : Kern} {t : ℝ}

def ActualLeftCenterQuadratic (Γ β : ℝ) (D : Kern) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ t in 𝓝[<] (1:ℝ),
    ∃ Y ∈ ampCenters Γ β t, ‖Y-D‖^2 ≤ ε*(1-t)

/-- The two terms are the actual center displacement and the explicit
change of quenched amplitude. The unit clock is not rescaled twice. -/
theorem ring_field_displacement_bound (β : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ‖ringField β t Y-ringField β 1 D‖ ≤ (β^2/2)*‖Y-D‖+(β^2*‖D‖)*(1-t) := by
  have hd := (sub_pos.mpr ht1).ne'
  have hn : ‖Y-D‖ ≤ (‖Y-D‖/(1-t))*|t-1| := by
    rw [abs_of_neg (sub_neg.mpr ht1),neg_sub,div_mul_cancel₀ _ hd]
  calc
    _ ≤ (β^2/2*(‖Y-D‖/(1-t))+β^2*‖D‖)*(1-t) := field_lip β ht ht1 hn
    _ = _ := by rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd]

theorem actual_left_field_quadratic_of_center (h : ActualLeftCenterQuadratic Γ β D) :
    ActualLeftFieldQuadratic Γ β D := by
  let A := β^2/2
  let B := β^2*‖D‖
  intro ε he
  let η := ε/(4*(A^2+1))
  have hη : 0 < η := by unfold η; positivity
  have hη' : 2*A^2*η ≤ ε/2 := by
    change 2*A^2*(ε/(4*(A^2+1))) ≤ ε/2
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have hs : Tendsto (fun t : ℝ => 1-t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa using (((tendsto_id (x:=𝓝 (1:ℝ))).const_sub 1).mono_left
      (nhdsWithin_le_nhds (s:=Set.Iio 1)))
  have hp : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  have hsmall := (hs.const_mul (2*B^2)).eventually
    (gt_mem_nhds (show 2*B^2*0<ε/2 by simpa using half_pos he))
  refine ((h η hη).and_eventually (hp.and (eventually_mem_nhdsWithin.and hsmall))).mono ?_
  rintro t ⟨⟨Y,y,q⟩,ht,ht1,hs⟩
  change t<1 at ht1
  change 2*B^2*(1-t)<ε/2 at hs
  have hδ := sub_nonneg.mpr ht1.le
  have hF : ‖ringField β t Y-ringField β 1 D‖ ≤ A*‖Y-D‖+B*(1-t) :=
    ring_field_displacement_bound β ht ht1
  have hF2 := pow_le_pow_left₀ (norm_nonneg _) hF 2
  have hx : ‖ringField β t Y-ringField β 1 D‖^2 ≤
      2*A^2*‖Y-D‖^2+2*B^2*(1-t)^2 := by
    nlinarith [sq_nonneg (A*‖Y-D‖-B*(1-t))]
  refine ⟨Y,y,hx.trans ?_⟩
  calc
    2*A^2*‖Y-D‖^2+2*B^2*(1-t)^2 ≤ (2*A^2*η)*(1-t)+(2*B^2*(1-t))*(1-t) := by
      rw [mul_assoc (2*A^2) η (1-t), mul_assoc (2*B^2) (1-t) (1-t), ← pow_two]
      exact add_le_add (mul_le_mul_of_nonneg_left q (by positivity)) le_rfl
    _ ≤ (ε/2)*(1-t)+(ε/2)*(1-t) :=
      add_le_add (mul_le_mul_of_nonneg_right hη' hδ)
        (mul_le_mul_of_nonneg_right hs.le hδ)
    _ = ε*(1-t) := by ring

theorem clock_l2sq_le_uniform_mul_l1 (Z : Kern) {M : ℝ}
    (h : ∀ᵐ x ∂clock2, |Z x| ≤ M) :
    ‖Z‖^2 ≤ M*∫ x, |Z x| ∂clock2 := by
  have j : Integrable (fun x => |Z x|) clock2 :=
    ((Lp.memLp Z).integrable (by norm_num)).abs
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) Z Z) (j.const_mul M)
  filter_upwards [h] with x hx
  rw [Real.inner_apply,← sq,← sq_abs]
  simpa only [pow_two] using mul_le_mul_of_nonneg_right hx (abs_nonneg (Z x))

/-- This is a checkable sufficient rate gate on the same actual optimizer:
an L¹ O(1−t) estimate and a qualitative essential uniform estimate.
The uniform estimate itself need not have any quantitative rate. -/
def ActualLeftL1Uniform (Γ β : ℝ) (D : Kern) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → ∃ᶠ t in 𝓝[<] (1:ℝ),
    ∃ Y ∈ ampCenters Γ β t,
      (∫ x, |(Y-D) x| ∂clock2) ≤ C*(1-t) ∧
      ∀ᵐ x ∂clock2, |(Y-D) x| ≤ η

theorem actual_left_center_quadratic_of_l1_uniform (h : ActualLeftL1Uniform Γ β D) :
    ActualLeftCenterQuadratic Γ β D := by
  obtain ⟨C,hC,s⟩ := h
  intro ε he
  let η := ε/(C+1)
  have hη : 0 < η := by unfold η; positivity
  have m : η*C ≤ ε := by
    dsimp only [η]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  refine ((s η hη).and_eventually eventually_mem_nhdsWithin).mono ?_
  rintro t ⟨⟨Y,y,r,q⟩,ht⟩
  change t<1 at ht
  exact ⟨Y,y,(clock_l2sq_le_uniform_mul_l1 (Y-D) q).trans <|
    (mul_le_mul_of_nonneg_left r hη.le).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right m (sub_nonneg.mpr ht.le)⟩

theorem actual_left_field_quadratic_of_l1_uniform (h : ActualLeftL1Uniform Γ β D) :
    ActualLeftFieldQuadratic Γ β D :=
  actual_left_field_quadratic_of_center (actual_left_center_quadratic_of_l1_uniform h)

end SK
end
end
#print axioms SK.ring_field_displacement_bound
#print axioms SK.actual_left_field_quadratic_of_center
#print axioms SK.clock_l2sq_le_uniform_mul_l1
#print axioms SK.actual_left_center_quadratic_of_l1_uniform
#print axioms SK.actual_left_field_quadratic_of_l1_uniform
