module

public import SKR102ReflectedMidpointClock
public import SKR102OriginalResidualFields

@[expose] public section


noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Micro WardSpectral
open scoped ENNReal Topology RealInnerProductSpace
namespace SK

abbrev r102HalfProduct : Measure (ℝ×ℝ) := r102HalfClock.prod r102HalfClock
def r102HalfForm (L : (ℝ×ℝ)→ℝ) (f g : ℝ→ℝ) :=
  ∫ z,L z*f z.1*g z.2 ∂r102HalfProduct
def r102SameHalfOsc (β u w : ℝ) (z : ℝ×ℝ) :=
  (β^2/2)*r102ProbeBath β u w (β*(z.1-z.2))
def r102CrossHalfOsc (β u w : ℝ) (z : ℝ×ℝ) :=
  (β^2/2)*r102ProbeBath β u w (β*(z.1+z.2))

theorem r102_halfMem : ∀ᵐ s ∂r102HalfClock,s∈Ioc (0:ℝ) (1/2) :=
  ae_restrict_mem measurableSet_Ioc

theorem r102_halfPairMem : ∀ᵐ z ∂r102HalfProduct,
    z.1∈Ioc (0:ℝ) (1/2) ∧ z.2∈Ioc (0:ℝ) (1/2) :=
  (Measure.quasiMeasurePreserving_fst.ae r102_halfMem).and
    (Measure.quasiMeasurePreserving_snd.ae r102_halfMem)

private theorem bath_even (β u w : ℝ) (hb : 0<β) : Function.Even (r102ProbeBath β u w) := by
  intro t
  simp only [r102ProbeBath,PhysicalRenewal.Mehl.originalFoldedBath,Fintype.sum_unique]
  rw [(SKFock.periodicOsc_even w β hb) t]

theorem r102_osc_half_bounds {β u w : ℝ} (hb : 0<β) (hu : 0<u) (hw : 0<w) :
    (Measurable (r102SameHalfOsc β u w) ∧ ∀ z,|r102SameHalfOsc β u w z|≤u) ∧
    (Measurable (r102CrossHalfOsc β u w) ∧ ∀ z,|r102CrossHalfOsc β u w z|≤u) := by
  obtain ⟨m,_,b⟩ := r102_pure_probe_physical_bath_geometry hb hu hw
  have f (t : ℝ) : |(β^2/2)*r102ProbeBath β u w t|≤u := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (b t).1)]
    have e := mul_le_mul_of_nonneg_left (b t).2 (show 0≤β^2/2 by positivity)
    have a : β^2/2*(2*u/β^2)=u := by field_simp [hb.ne']
    exact e.trans_eq a
  exact ⟨⟨measurable_const.mul (m.measurable.comp
      (measurable_const.mul (measurable_fst.sub measurable_snd))),fun _=>f _⟩,
    ⟨measurable_const.mul (m.measurable.comp
      (measurable_const.mul (measurable_fst.add measurable_snd))),fun _=>f _⟩⟩

theorem r102_halfForm_int {L : (ℝ×ℝ)→ℝ} {f g : ℝ→ℝ} {u : ℝ}
    (mL : Measurable L) (bL : ∀ z,|L z|≤u)
    (mf : Measurable f) (mg : Measurable g) (bf : ∀ s,|f s|≤1) (bg : ∀ s,|g s|≤1) :
    Integrable (fun z=>L z*f z.1*g z.2) r102HalfProduct := by
  apply (integrable_const u).mono' (((mL.mul (mf.comp measurable_fst)).mul
    (mg.comp measurable_snd)).aestronglyMeasurable)
  exact Eventually.of_forall fun z=>by
    change ‖L z*f z.1*g z.2‖≤u
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (bg _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (bf _)).trans (bL _))

theorem r102_halfForm_bound {L : (ℝ×ℝ)→ℝ} {f g : ℝ→ℝ} {u : ℝ} (u0 : 0≤u)
    (_mL : Measurable L) (bL : ∀ z,|L z|≤u)
    (_mf : Measurable f) (_mg : Measurable g) (bf : ∀ s,|f s|≤1) (bg : ∀ s,|g s|≤1) :
    |r102HalfForm L f g|≤u := by
  unfold r102HalfForm
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const u) (Eventually.of_forall fun z=>?_)).trans ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (bg _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (bf _)).trans (bL _))
  · have e : r102HalfProduct Set.univ=ENNReal.ofReal ((1/2:ℝ)*(1/2)) := by
      rw [← Set.univ_prod_univ,Measure.prod_prod,Measure.restrict_apply MeasurableSet.univ,univ_inter,
        Real.volume_Ioc,sub_zero,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)]
    rw [MeasureTheory.integral_const]
    change (r102HalfProduct Set.univ).toReal*u≤u
    rw [e,ENNReal.toReal_ofReal (by positivity)]
    linarith

theorem r102_halfForm_limit {L : (ℝ×ℝ)→ℝ} {f g : ℕ→ℝ→ℝ} {F G : ℝ→ℝ} {u : ℝ}
    (mL : Measurable L) (bL : ∀ z,|L z|≤u)
    (mf : ∀ k,Measurable (f k)) (mg : ∀ k,Measurable (g k))
    (bf : ∀ k s,|f k s|≤1) (bg : ∀ k s,|g k s|≤1)
    (hf : ∀ᵐ s ∂r102HalfClock,Tendsto (fun k=>f k s) atTop (𝓝 (F s)))
    (hg : ∀ᵐ s ∂r102HalfClock,Tendsto (fun k=>g k s) atTop (𝓝 (G s))) :
    Tendsto (fun k=>r102HalfForm L (f k) (g k)) atTop (𝓝 (r102HalfForm L F G)) := by
  unfold r102HalfForm
  apply tendsto_integral_of_dominated_convergence (fun _=>u)
  · intro k
    exact (((mL.mul ((mf k).comp measurable_fst)).mul ((mg k).comp measurable_snd))).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (bg k _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (bf k _)).trans (bL _))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf,Measure.quasiMeasurePreserving_snd.ae hg]
      with z a b
    exact (a.const_mul (L z)).mul b

theorem r102_single_site_full_half_split {β u w : ℝ} (hb : 0<β) (hu : 0<u) (hw : 0<w)
    {f : ℝ→ℝ} (mf : Measurable f) (bf : ∀ s,|f s|≤1) :
    (∫ z,r102SameHalfOsc β u w z*f z.1*f z.2 ∂clock2) =
      r102HalfForm (r102SameHalfOsc β u w) f f +
      r102HalfForm (r102CrossHalfOsc β u w) f (f∘r102ReflectClock) +
      r102HalfForm (r102CrossHalfOsc β u w) (f∘r102ReflectClock) f +
      r102HalfForm (r102SameHalfOsc β u w) (f∘r102ReflectClock) (f∘r102ReflectClock) := by
  let D := r102SameHalfOsc β u w
  let W := r102CrossHalfOsc β u w
  let g := f∘r102ReflectClock
  let J (z : ℝ×ℝ) := D z*f z.1*f z.2
  obtain ⟨⟨mD,bD⟩,⟨mW,bW⟩⟩ := r102_osc_half_bounds hb hu hw
  have mg := mf.comp r102_reflectClock_measurable
  have mj := (mD.mul (mf.comp measurable_fst)).mul (mf.comp measurable_snd)
  have bj (z : ℝ×ℝ) : |J z|≤u := by
    unfold J
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (bf _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (bf _)).trans (bD _))
  have ev := bath_even β u w hb
  have pB := (r102_pure_probe_physical_bath_geometry hb hu hw).2.1
  have subB (t : ℝ) : r102ProbeBath β u w (t-β)=r102ProbeBath β u w t := by
    have e := pB (t-β)
    rw [sub_add_cancel] at e
    exact e.symm
  have h1 (z : ℝ×ℝ) : D (z.1,r102ReflectClock z.2)=W z := by
    unfold D W r102SameHalfOsc r102CrossHalfOsc r102ReflectClock
    rw [show β*(z.1-(1-z.2))=β*(z.1+z.2)-β by ring,subB]
  have h2 (z : ℝ×ℝ) : D (r102ReflectClock z.1,z.2)=W z := by
    unfold D W r102SameHalfOsc r102CrossHalfOsc r102ReflectClock
    rw [show β*(1-z.1-z.2)= -(β*(z.1+z.2)-β) by ring,ev,subB]
  have h3 (z : ℝ×ℝ) : D (r102ReflectClock z.1,r102ReflectClock z.2)=D z := by
    unfold D r102SameHalfOsc r102ReflectClock
    rw [show β*(1-z.1-(1-z.2))= -(β*(z.1-z.2)) by ring,ev]
  have c : (∫ z,J z ∂clock2)=∫ z,J z+J (z.1,r102ReflectClock z.2)+
      J (r102ReflectClock z.1,z.2)+J (r102ReflectClock z.1,r102ReflectClock z.2) ∂r102HalfProduct :=
    r102_clock_pair_half_integral (F:=J) mj bj
  have j1 (z : ℝ×ℝ) : J (z.1,r102ReflectClock z.2)=W z*f z.1*g z.2 := by
    unfold J g
    rw [h1]
    rfl
  have j2 (z : ℝ×ℝ) : J (r102ReflectClock z.1,z.2)=W z*g z.1*f z.2 := by
    unfold J g
    rw [h2]
    rfl
  have j3 (z : ℝ×ℝ) : J (r102ReflectClock z.1,r102ReflectClock z.2)=D z*g z.1*g z.2 := by
    unfold J g
    rw [h3]
    rfl
  change (∫ z,J z ∂clock2)=_
  rw [c]
  simp_rw [j1,j2,j3]
  have i1 := r102_halfForm_int mD bD mf mf bf bf
  have i2 := r102_halfForm_int mW bW mf mg bf (fun s=>bf (r102ReflectClock s))
  have i3 := r102_halfForm_int mW bW mg mf (fun s=>bf (r102ReflectClock s)) bf
  have i4 := r102_halfForm_int mD bD mg mg (fun s=>bf (r102ReflectClock s)) (fun s=>bf (r102ReflectClock s))
  unfold r102HalfForm
  rw [MeasureTheory.integral_add (f:=fun z=>D z*f z.1*f z.2+W z*f z.1*g z.2+W z*g z.1*f z.2)
    (g:=fun z=>D z*g z.1*g z.2) ((i1.add i2).add i3) i4,
    MeasureTheory.integral_add (f:=fun z=>D z*f z.1*f z.2+W z*f z.1*g z.2)
      (g:=fun z=>W z*g z.1*f z.2) (i1.add i2) i3,
    MeasureTheory.integral_add (f:=fun z=>D z*f z.1*f z.2) (g:=fun z=>W z*f z.1*g z.2) i1 i2]

def r102HalfMinus (β w : ℝ) (f : ℝ→ℝ) :=
  ∫ s,Real.exp (-β*s*w)*f s ∂r102HalfClock
def r102HalfPlus (β w : ℝ) (f : ℝ→ℝ) :=
  ∫ s,Real.exp (β*s*w)*f s ∂r102HalfClock

private theorem half_exp_integrable {k : ℝ} {f : ℝ→ℝ} (mf : Measurable f) (bf : ∀ s,|f s|≤1) :
    Integrable (fun s=>Real.exp (k*s)*f s) r102HalfClock := by
  apply (integrable_const (Real.exp |k|)).mono'
    (((measurable_const.mul measurable_id).exp.mul mf).aestronglyMeasurable)
  filter_upwards [r102_halfMem] with s hs
  have h : |s|≤1 := (abs_of_nonneg hs.1.le).trans_le (by linarith only [hs.2])
  have b : Real.exp (k*s)≤Real.exp |k| := Real.exp_le_exp.mpr
    ((le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) h))
  change ‖Real.exp (k*s)*f s‖≤Real.exp |k|
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (bf _)).trans b

set_option maxHeartbeats 900000 in
theorem r102_crossHalf_factor {β u w : ℝ} (hb : 0<β) (hu : 0<u) (hw : 0<w)
    {f g : ℝ→ℝ} (mf : Measurable f) (mg : Measurable g) (bf : ∀ s,|f s|≤1) (bg : ∀ s,|g s|≤1) :
    r102HalfForm (r102CrossHalfOsc β u w) f g =
      (u/(1+Real.exp (-β*w)))*
        (r102HalfMinus β w f*r102HalfMinus β w g+
          Real.exp (-β*w)*(r102HalfPlus β w f*r102HalfPlus β w g)) := by
  let f₁ := fun s=>Real.exp (-β*s*w)*f s
  let g₁ := fun s=>Real.exp (-β*s*w)*g s
  let f₂ := fun s=>Real.exp (β*s*w)*f s
  let g₂ := fun s=>Real.exp (β*s*w)*g s
  have iF₁ : Integrable f₁ r102HalfClock := by
    simpa only [f₁, mul_right_comm (-β) _ w] using half_exp_integrable (k:=(-β)*w) mf bf
  have iG₁ : Integrable g₁ r102HalfClock := by
    simpa only [g₁, mul_right_comm (-β) _ w] using half_exp_integrable (k:=(-β)*w) mg bg
  have iF₂ : Integrable f₂ r102HalfClock := by
    simpa only [f₂, mul_right_comm β _ w] using half_exp_integrable (k:=β*w) mf bf
  have iG₂ : Integrable g₂ r102HalfClock := by
    simpa only [g₂, mul_right_comm β _ w] using half_exp_integrable (k:=β*w) mg bg
  let a := u/(1+Real.exp (-β*w))
  have e : r102HalfForm (r102CrossHalfOsc β u w) f g =
      ∫ z,a*(f₁ z.1*g₁ z.2+Real.exp (-β*w)*(f₂ z.1*g₂ z.2)) ∂r102HalfProduct := by
    unfold r102HalfForm
    apply integral_congr_ae
    filter_upwards [r102_halfPairMem] with z hz
    have hs : β*z.1∈Icc (0:ℝ) (β/2) :=
      ⟨mul_nonneg hb.le hz.1.1.le,(mul_le_mul_of_nonneg_left hz.1.2 hb.le).trans_eq (by ring)⟩
    have ht : β*z.2∈Icc (0:ℝ) (β/2) :=
      ⟨mul_nonneg hb.le hz.2.1.le,(mul_le_mul_of_nonneg_left hz.2.2 hb.le).trans_eq (by ring)⟩
    have h := r102_probe_cross_half_rank_two hb hu hw hs ht
    change ((β^2/2)*r102ProbeBath β u w (β*(z.1+z.2)))*f z.1*g z.2=_
    rw [mul_add,h]
    simp only [f₁,g₁,f₂,g₂,a,neg_mul]
    ring
  have addF : (∫ z : ℝ×ℝ,f₁ z.1*g₁ z.2+Real.exp (-β*w)*(f₂ z.1*g₂ z.2) ∂r102HalfProduct) =
      (∫ z : ℝ×ℝ,f₁ z.1*g₁ z.2 ∂r102HalfProduct)+
        ∫ z : ℝ×ℝ,Real.exp (-β*w)*(f₂ z.1*g₂ z.2) ∂r102HalfProduct :=
    MeasureTheory.integral_add (μ:=r102HalfProduct)
      (f:=fun z : ℝ×ℝ=>f₁ z.1*g₁ z.2)
      (g:=fun z : ℝ×ℝ=>Real.exp (-β*w)*(f₂ z.1*g₂ z.2))
      (iF₁.mul_prod iG₁) ((iF₂.mul_prod iG₂).const_mul _)
  rw [e,MeasureTheory.integral_const_mul,addF,MeasureTheory.integral_const_mul,
    integral_prod_mul f₁ g₁,integral_prod_mul f₂ g₂]
  rfl

#print axioms SK.r102_single_site_full_half_split
#print axioms SK.r102_halfForm_limit
#print axioms SK.r102_crossHalf_factor
end SK
