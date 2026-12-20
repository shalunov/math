module
public import SKOriginalMarkedSite
public import SKProjectionResidual
public import SKClockCone
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro Finset Set ProbabilityTheory
open scoped ENNReal Classical
namespace SK
namespace ProjectedOverlap

variable {n : ℕ} {I : Type} [Fintype I]

/-- Literal decoded physical one-spin history on the original unit
clock, viewed as an L² vector. -/
def spinRail (x : Rail 1) (t : ℝ) := s (unrollRail x t) (0:Fin 1)

theorem spinRail_joint : Measurable (fun z : Rail 1×ℝ=>spinRail z.1 z.2) :=
  (measurable_of_finite (fun w : Cube 1=>s w (0:Fin 1))).comp (unrollRail_joint 1)

theorem spinRail_abs (x : Rail 1) (t : ℝ) : |spinRail x t|=1 := by
  unfold spinRail s
  split_ifs <;> norm_num

theorem spinRail_mem (x : Rail 1) : MemLp (spinRail x) 2 clock :=
  MemLp.of_bound (Measurable.of_uncurry_left spinRail_joint).aestronglyMeasurable 1
    (Eventually.of_forall fun t=>by rw [Real.norm_eq_abs,spinRail_abs])

def spinVector (x : Rail 1) : ClockVector := (spinRail_mem x).toLp _

theorem spinVector_inner (x y : Rail 1) :
    inner ℝ (spinVector x) (spinVector y)=∫ t,spinRail x t*spinRail y t ∂clock := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(spinRail_mem x).coeFn_toLp,(spinRail_mem y).coeFn_toLp] with t h g
  change inner ℝ ((spinRail_mem x).toLp _ t) ((spinRail_mem y).toLp _ t)=_
  simp only [h,g,Real.inner_apply]

theorem spinVector_unit (x : Rail 1) : ‖spinVector x‖=1 := by
  have h (t : ℝ) : spinRail x t*spinRail x t=1 := by
    nlinarith only [show spinRail x t^2=1 by rw [← sq_abs,spinRail_abs];norm_num]
  have q : ‖spinVector x‖^2=1 := by
    rw [← real_inner_self_eq_norm_sq,spinVector_inner]
    simp_rw [h]
    simp
  nlinarith only [q,norm_nonneg (spinVector x)]

/-- Orthogonal Fourier features of the actual decoded one-spin rail,
not measurements at the cell centers. -/
def railFeature (e : I→ClockVector) (x : Rail 1) (j : I) := inner ℝ (e j) (spinVector x)

omit [Fintype I] in
theorem railFeature_meas (e : I→ClockVector) : Measurable (railFeature e) := by
  apply measurable_pi_lambda
  intro j
  have eq (x : Rail 1) : railFeature e x j = ∫ t,e j t*spinRail x t ∂clock := by
    unfold railFeature
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(spinRail_mem x).coeFn_toLp] with t ht
    change inner ℝ (e j t) ((spinRail_mem x).toLp _ t)=_
    simp [ht,mul_comm]
  simp_rw [eq]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (((Lp.stronglyMeasurable (e j)).measurable.comp measurable_snd).mul
    spinRail_joint).stronglyMeasurable

omit [Fintype I] in
theorem railFeature_bound {e : I→ClockVector} (he : Orthonormal ℝ e)
    (x : Rail 1) (j : I) : |railFeature e x j|≤1 := by
  unfold railFeature
  simpa [he.norm_eq_one j,spinVector_unit] using
    (abs_real_inner_le_norm (e j) (spinVector x))

def keepRail (e : I→ClockVector) (x : Rail 1) : ClockVector := ∑ j,railFeature e x j • e j

def tailRail (e : I→ClockVector) (x : Rail 1) : ClockVector := spinVector x - keepRail e x

theorem rail_gram_split {e : I→ClockVector} (he : Orthonormal ℝ e) (x y : Rail 1) :
    inner ℝ (spinVector x) (spinVector y) =
      (∑ j,railFeature e x j*railFeature e y j)+inner ℝ (tailRail e x) (tailRail e y) := by
  have hK (u v : Rail 1) : inner ℝ (keepRail e u) (keepRail e v) =
      ∑ j,railFeature e u j*railFeature e v j := by
    unfold keepRail
    simpa [starRingEnd_apply] using (he.inner_sum (railFeature e u) (railFeature e v) Finset.univ)
  have hp (u v : Rail 1) : inner ℝ (keepRail e u) (spinVector v) =
      ∑ j,railFeature e u j*railFeature e v j := by
    simp [keepRail,sum_inner,real_inner_smul_left,railFeature]
  have hq (u v : Rail 1) : inner ℝ (spinVector u) (keepRail e v) =
      ∑ j,railFeature e u j*railFeature e v j := by
    rw [real_inner_comm,hp]
    exact Finset.sum_congr rfl (fun _ _=>mul_comm ..)
  rw [tailRail,tailRail,inner_sub_left,inner_sub_right,inner_sub_right,hK,hp,hq]
  ring

theorem rail_tail_norm_sq {e : I→ClockVector} (he : Orthonormal ℝ e) (x : Rail 1) :
    ‖tailRail e x‖^2=1-∑ j,(railFeature e x j)^2 := by
  have hi := rail_gram_split he x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,spinVector_unit,one_pow] at hi
  simp_rw [← pow_two] at hi
  linarith only [hi]

theorem railTail_sq_tame {e : I→ClockVector} (he : Orthonormal ℝ e) :
    Tame (fun x=>‖tailRail e x‖^2) := by
  simp_rw [rail_tail_norm_sq he]
  refine ⟨measurable_const.sub (Finset.measurable_fun_sum _
    (fun j _=>((measurable_pi_apply j).comp (railFeature_meas e)).pow_const _)),1,fun x=>?_⟩
  apply abs_le.mpr
  have h := rail_tail_norm_sq he x
  have g : 0≤∑ j,(railFeature e x j)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  constructor <;> linarith only [h,g,sq_nonneg ‖tailRail e x‖]

theorem railRetained_gram_bound {e : I→ClockVector} (he : Orthonormal ℝ e) (x y : Rail 1) :
    |∑ j,railFeature e x j*railFeature e y j|≤1 := by
  have h (u : Rail 1) : ∑ j,|railFeature e u j|^2≤1 := by
    simp only [sq_abs]
    linarith only [rail_tail_norm_sq he u,sq_nonneg ‖tailRail e u‖]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul]
  have q := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>show
      |railFeature e x j| *|railFeature e y j| ≤
      (|railFeature e x j|^2+|railFeature e y j|^2)/2 by
        nlinarith only [sq_nonneg (|railFeature e x j|-|railFeature e y j|)])
  rw [← Finset.sum_div,Finset.sum_add_distrib] at q
  linarith only [q,h x,h y]

theorem original_rail_bond_eq (β : ℝ) (x : Fin n→Rail 1) (e : Bond n) :
    rails β (joinRails x) e =
      (β/Real.sqrt (2*n))*inner ℝ (spinVector (x e.1)) (spinVector (x e.2)) := by
  rw [spinVector_inner,← integral_const_mul]
  unfold rails coeff
  apply integral_congr_ae
  filter_upwards with t
  rfl

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.rail_gram_split
#print axioms SK.ProjectedOverlap.original_rail_bond_eq
