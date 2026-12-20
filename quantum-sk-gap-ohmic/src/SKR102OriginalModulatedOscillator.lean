module

public import SKR102PositiveOscillatorProbe
public import SKCommonProbes

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK

/-- Relative modulations of the actual oscillator coupling, in unit clock.
The Gaussian fold uses one multiplier on each of its two pins. -/
def r102RawModulatedProbe (β a w ε : ℝ) (f : ℝ → ℝ) (v : ℝ × ℝ) :=
  (β^2/2 * r102ProbeBath β a w (β*v.1-β*v.2)) *
    ((1+ε*f v.1)*(1+ε*f v.2))

private theorem r102_osc_mul_mem {β w : ℝ} (hb : 0<β) {f : (ℝ×ℝ) → ℝ}
    (mf : Measurable f) {M : ℝ} (hM : 0≤M) (bf : ∀ v, |f v|≤M) :
    MemLp (fun v=>f v*oscillator β w v) 2 clock2 := by
  refine MemLp.of_bound (mf.aestronglyMeasurable.mul (osc_mem hb w).aestronglyMeasurable) M ?_
  filter_upwards [osc_bound hb] with v hv
  simp only [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_right (bf v) (abs_nonneg _)).trans
    (mul_le_of_le_one_right hM (hv w))

theorem r102_osc_mul_linear_mem {β w : ℝ} (hb : 0<β) {f : ℝ→ℝ} (tf : Tame f) :
    MemLp (fun v=>((f v.1+f v.2)*oscillator β w v)) 2 clock2 :=
  r102_osc_mul_mem (f:=fun v=>f v.1+f v.2) hb
    ((tf.1.comp measurable_fst).add (tf.1.comp measurable_snd))
    (add_nonneg ((abs_nonneg _).trans (tf.2.choose_spec 0))
      ((abs_nonneg _).trans (tf.2.choose_spec 0)))
    (fun v=>(abs_add_le (f v.1) (f v.2)).trans
      (add_le_add (tf.2.choose_spec _) (tf.2.choose_spec _)))

theorem r102_osc_mul_quad_mem {β w : ℝ} (hb : 0<β) {f : ℝ→ℝ} (tf : Tame f) :
    MemLp (fun v=>((f v.1*f v.2)*oscillator β w v)) 2 clock2 := by
  refine r102_osc_mul_mem (f:=fun v=>f v.1*f v.2) hb
    ((tf.1.comp measurable_fst).mul (tf.1.comp measurable_snd))
    (sq_nonneg tf.2.choose) (fun v=>?_ )
  rw [abs_mul,pow_two]
  exact mul_le_mul (tf.2.choose_spec _) (tf.2.choose_spec _) (abs_nonneg _)
    ((abs_nonneg _).trans (tf.2.choose_spec 0))

/-- First variation of the oscillator mark: both endpoints, not one. -/
def r102OscModLinear {β : ℝ} (hb : 0<β) (a w : ℝ) (f : ℝ→ℝ) (tf : Tame f) : Kern :=
  a • (r102_osc_mul_linear_mem (w:=w) hb tf).toLp _

/-- The exact quadratic remainder; there is no higher-order Taylor error. -/
def r102OscModQuadratic {β : ℝ} (hb : 0<β) (a w : ℝ) (f : ℝ→ℝ) (tf : Tame f) : Kern :=
  a • (r102_osc_mul_quad_mem (w:=w) hb tf).toLp _

def r102OscModMark {β : ℝ} (hb : 0<β) (a w ε : ℝ) (f : ℝ→ℝ) (tf : Tame f) : Kern :=
  a • probeMark hb w + ε • r102OscModLinear hb a w f tf + ε^2 • r102OscModQuadratic hb a w f tf

theorem r102_original_modulated_probe_linear_ae {β : ℝ} (hb : 0<β) (a w : ℝ)
    (f : ℝ→ℝ) (tf : Tame f) :
    (r102OscModLinear hb a w f tf : ℝ×ℝ→ℝ) =ᵐ[clock2]
      fun v=>a*((f v.1+f v.2)*oscillator β w v) := by
  let mem := r102_osc_mul_linear_mem (w:=w) hb tf
  unfold r102OscModLinear
  filter_upwards [Lp.coeFn_smul a (mem.toLp _),mem.coeFn_toLp] with v hs hv
  change (a • mem.toLp _) v=_
  rw [hs]
  change a*(mem.toLp _) v=_
  rw [hv]

theorem r102_original_modulated_probe_quadratic_ae {β : ℝ} (hb : 0<β) (a w : ℝ)
    (f : ℝ→ℝ) (tf : Tame f) :
    (r102OscModQuadratic hb a w f tf : ℝ×ℝ→ℝ) =ᵐ[clock2]
      fun v=>a*((f v.1*f v.2)*oscillator β w v) := by
  let mem := r102_osc_mul_quad_mem (w:=w) hb tf
  unfold r102OscModQuadratic
  filter_upwards [Lp.coeFn_smul a (mem.toLp _),mem.coeFn_toLp] with v hs hv
  change (a • mem.toLp _) v=_
  rw [hs]
  change a*(mem.toLp _) v=_
  rw [hv]

theorem r102_original_modulated_probe_mark_ae {β a w : ℝ} (hb : 0<β) (ha : 0<a) (hw : 0<w)
    (ε : ℝ) (f : ℝ→ℝ) (tf : Tame f) :
    (r102OscModMark hb a w ε f tf : ℝ×ℝ→ℝ) =ᵐ[clock2] r102RawModulatedProbe β a w ε f := by
  let L := r102OscModLinear hb a w f tf
  let Q := r102OscModQuadratic hb a w f tf
  unfold r102OscModMark
  filter_upwards [Lp.coeFn_add (a • probeMark hb w + ε • L) (ε^2 • Q),
    Lp.coeFn_add (a • probeMark hb w) (ε • L),Lp.coeFn_smul ε L,Lp.coeFn_smul (ε^2) Q,
    (r102_physical_probe_mark_ae hb ha hw).symm,ae_clock,
    r102_original_modulated_probe_linear_ae hb a w f tf,
    r102_original_modulated_probe_quadratic_ae hb a w f tf] with v h0 h1 h2 h3 h4 hvclock h5 h6
  rw [h0]
  change (a • probeMark hb w + ε • L) v+(ε^2 • Q) v=_
  rw [h1]
  change (a • probeMark hb w) v+(ε • L) v+(ε^2 • Q) v=_
  rw [h2,h3,h4]
  change _+ε*L v+ε^2*Q v=_
  rw [show L v=_ from h5,show Q v=_ from h6,r102RawModulatedProbe]
  have hv : β^2/2*r102ProbeBath β a w (β*v.1-β*v.2)=a*oscillator β w v := by
    exact r102_physical_probe_pair_point hb ha hw v
      (time_gap (clock_duration hb hvclock.1) (clock_duration hb hvclock.2))
  rw [hv]
  ring



/-- The modulated physical two-pin half action is the *actual* finite
marked spin action, with the same quadratically expanded Hartree mark. -/
theorem r102_original_modulated_probe_action {n : ℕ} {β a w : ℝ}
    (hb : 0<β) (ha : 0<a) (hw : 0<w)
    (ε : ℝ) (f : ℝ→ℝ) (tf : Tame f) (p : History n) :
    localMark β (r102OscModMark hb a w ε f tf) p =
      (n:ℝ)*(∫ v,r102RawModulatedProbe β a w ε f v*crossQ β p p v ∂clock2) := by
  rw [localMark,test_repr]
  congr 1
  apply integral_congr_ae
  exact (r102_original_modulated_probe_mark_ae hb ha hw ε f tf).mono
    (fun v h=>congrArg (·*crossQ β p p v) h)

/-- Exact finite change of weight (any other static marks are retained). -/
theorem r102_original_modulated_probe_path_weight {n : ℕ} {β a w : ℝ}
    (hb : 0<β) (ha : 0<a) (hw : 0<w) (K : Kern) (ε : ℝ)
    (f : ℝ→ℝ) (tf : Tame f) (g : Sample n) (p : History n) :
    pathWeight β 1 0 (K+r102OscModMark hb a w ε f tf) g p =
      pathWeight β 1 0 K g p*
        Real.exp ((n:ℝ)*(∫ v,r102RawModulatedProbe β a w ε f v*crossQ β p p v ∂clock2)) := by
  rw [← r102_original_modulated_probe_action hb ha hw ε f tf p]
  simp only [pathWeight,markTerm,one_mul,zero_mul,add_zero,localMark,inner_add_left,
    mul_add,add_assoc,← Real.exp_add]

/-- At every finite disorder sample, the modulated factor is in both
the numerator and the partition normalization of the actual spin law. -/
theorem r102_original_modulated_probe_normalized {n : ℕ} {Γ β a w : ℝ}
    (hΓ : 0≤Γ) (hb : 0<β) (ha : 0<a) (hw : 0<w) (K : Kern) (ε : ℝ)
    (f : ℝ→ℝ) (tf : Tame f) (g : Sample n) {A : Set (History n)} (hA : MeasurableSet A) :
    (tiltedPathLaw Γ β (K+r102OscModMark hb a w ε f tf) g).real A =
      (∫ p in A, pathWeight β 1 0 K g p *
        Real.exp ((n:ℝ)*(∫ v,r102RawModulatedProbe β a w ε f v*crossQ β p p v ∂clock2))
        ∂freeLoops n Γ β) /
      (∫ p, pathWeight β 1 0 K g p *
        Real.exp ((n:ℝ)*(∫ v,r102RawModulatedProbe β a w ε f v*crossQ β p p v ∂clock2))
        ∂freeLoops n Γ β) := by
  rw [tilted_real hΓ hb _ g hA,volumeZ]
  simp_rw [r102_original_modulated_probe_path_weight hb ha hw K ε f tf]

open SKPressureContact

/-- Modulating one calibrated coupling by `1+εx` replaces its
static *strength* a by a(1+εx)^2.  The subtraction leaves all
other modes in the actual reference mark. -/
def r102StaticOscModOffset (a x ε : ℝ) := a*((1+ε*x)^2-1)

/-- Exact use of Chapter 6 line 151: generic static differentiability
and a zero-mean time profile cancel the scalar averaged trace
majorant to first order. This step does not assume stationarity. -/
theorem r102_modulated_static_average_derivative
    {ι : Type*} [Fintype ι] {Γ β a w : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {J Y : Kern} (hGen : CommonProbes β (physicalF Γ β) J)
    (opt : Y∈optimizerSet β (physicalF Γ β) J)
    (μ x : ι→ℝ) (hmean : ∑ i,μ i*x i=0) :
    HasDerivAt (fun ε : ℝ=>∑ i,μ i*
      (envelope β (physicalF Γ β) (J+r102StaticOscModOffset a (x i) ε • probeMark hb w)
        -envelope β (physicalF Γ β) J)) 0 0 := by
  have h (i : ι) : HasDerivAt (r102StaticOscModOffset a (x i)) (2*a*x i) 0 := by
    have d : HasDerivAt (fun ε : ℝ=>1+ε*x i) (x i) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (x i)).const_add 1)
    have da := (((d.pow 2).sub_const 1).const_mul a)
    have dc : a*((2:ℕ)*(1+(0:ℝ)*x i)^(2-1)*x i)=2*a*x i := by norm_num; ring
    rw [dc] at da
    exact da
  have hz (i : ι) : r102StaticOscModOffset a (x i) 0=0 := by
    simp [r102StaticOscModOffset]
  have aD := common_derivative hg hb (physicalF_exact hg hb) hGen opt w
  have aD' (i : ι) := aD.comp_of_eq (0:ℝ) (h i) (hz i).symm
  have j (i : ι) : HasDerivAt (fun ε=>μ i*
      (envelope β (physicalF Γ β) (J+r102StaticOscModOffset a (x i) ε • probeMark hb w)
        -envelope β (physicalF Γ β) J)) (μ i*(oscProbe β Y w*(2*a*x i))) 0 :=
    (aD' i).sub_const _ |>.const_mul _
  have dsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>j i)
  have d0 : 0 = ∑ i,μ i*(oscProbe β Y w*(2*a*x i)) := by
    calc
      0 = (oscProbe β Y w*(2*a))*(∑ i,μ i*x i) := by rw [hmean,mul_zero]
      _ = ∑ i,μ i*(oscProbe β Y w*(2*a*x i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [←d0] at dsum
  exact dsum

/-- Exact first-order envelope output for a genuine generic positive
oscillator pressure optimizer. The sole physical premise is the
stated two-sided, same-model trace upper bound.  It is not a claim
that this trace bound is already implemented. -/
theorem r102_modulated_contact_pairing_zero
    {ι : Type*} [Fintype ι] {Γ β a w : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {B Y : Kern} {f : ℝ→ℝ} (tf : Tame f)
    (hGen : CommonProbes β (physicalF Γ β) (B+a • probeMark hb w))
    (opt : Y∈optimizerSet β (physicalF Γ β) (B+a • probeMark hb w))
    (μ x : ι→ℝ) (hmean : ∑ i,μ i*x i=0)
    (hTrace : ∀ᶠ ε : ℝ in 𝓝 0,
      envelope β (physicalF Γ β) (B+r102OscModMark hb a w ε f tf)-
        envelope β (physicalF Γ β) (B+a • probeMark hb w) ≤
      ∑ i,μ i*
        (envelope β (physicalF Γ β)
          (B+a • probeMark hb w+r102StaticOscModOffset a (x i) ε • probeMark hb w)-
          envelope β (physicalF Γ β) (B+a • probeMark hb w))) :
    inner ℝ Y (r102OscModLinear hb a w f tf)=0 := by
  let J := B+a • probeMark hb w
  let L := r102OscModLinear hb a w f tf
  let Q := r102OscModQuadratic hb a w f tf
  let P := envelope β (physicalF Γ β)
  let G := fun ε : ℝ=>∑ i,μ i*(P (J+r102StaticOscModOffset a (x i) ε • probeMark hb w)-P J)
  let k := fun ε : ℝ=>G ε-(ε*inner ℝ Y L+ε^2*inner ℝ Y Q)
  have G0 : G 0=0 := by simp [G,r102StaticOscModOffset]
  have Dg : HasDerivAt G 0 0 :=
    r102_modulated_static_average_derivative hg hb hGen opt μ x hmean
  have Dl : HasDerivAt (fun ε : ℝ=>ε*inner ℝ Y L) (inner ℝ Y L) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (inner ℝ Y L))
  have Dq : HasDerivAt (fun ε : ℝ=>ε^2*inner ℝ Y Q) 0 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (inner ℝ Y Q))
  have Dk : HasDerivAt k (-inner ℝ Y L) 0 := by
    have d := Dg.sub (Dl.add Dq)
    rw [add_zero,zero_sub] at d
    exact d
  have S : IsLocalMin k 0 := by
    filter_upwards [hTrace] with ε ht
    have cp := contact_compare hg hb (physicalF_exact hg hb) opt (B+r102OscModMark hb a w ε f tf)
    have e : J-(B+r102OscModMark hb a w ε f tf) = -(ε • L+ε^2 • Q) := by
      simp only [J,r102OscModMark,L,Q]
      abel
    rw [show B+a • probeMark hb w=J by rfl,e,inner_neg_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right] at cp
    change P (B+r102OscModMark hb a w ε f tf)-P J≤G ε at ht
    change G 0-(0*inner ℝ Y L+0^2*inner ℝ Y Q) ≤ G ε-(ε*inner ℝ Y L+ε^2*inner ℝ Y Q)
    rw [G0]
    linarith
  exact neg_eq_zero.mp (S.hasDerivAt_eq_zero Dk)

#print axioms SK.r102_original_modulated_probe_mark_ae
#print axioms SK.r102_original_modulated_probe_normalized
#print axioms SK.r102_modulated_static_average_derivative
#print axioms SK.r102_modulated_contact_pairing_zero

end SK
