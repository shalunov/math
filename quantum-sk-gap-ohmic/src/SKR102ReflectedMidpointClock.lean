module

public import SKR102FiniteCylinderHalfSquare
public import SKR102MeshCells
public import SKRContinuity

@[expose] public section


noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Micro WardSpectral
open scoped ENNReal Topology RealInnerProductSpace
namespace SK

abbrev r102HalfClock : Measure ℝ := volume.restrict (Ioc 0 (1/2))
def r102ReflectClock (s : ℝ) := 1-s
def r102HalfMid (m : ℕ) (s : ℝ) := (roundTime m (2*s)-1/(2*((m:ℝ)+1)))/2
def r102HalfMidPin (m : ℕ) (i : Fin (m+1)) := (((i:ℝ)+1)-(1/2))/(2*((m:ℝ)+1))
def r102HalfMidPins (β : ℝ) (m : ℕ) : Finset ℝ :=
  Finset.univ.image (fun i : Fin (m+1)=>β*r102HalfMidPin m i)

theorem r102_halfMid_tendsto (s : ℝ) : Tendsto (fun m=>r102HalfMid m s) atTop (𝓝 s) := by
  have h := (tendsto_nhdsWithin_iff.mp (round_right (2*s))).1
  have e : Tendsto (fun m : ℕ=>1/(2*((m:ℝ)+1))) atTop (𝓝 0) := by
    have e0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const (2:ℝ)
    simpa only [zero_div,div_div, mul_comm] using e0
  have out := (h.sub e).div_const 2
  have E : (2*s-0)/2=s := by ring
  rw [E] at out
  exact out

theorem r102_halfMid_eq_pin (m : ℕ) {s : ℝ} (hs : s∈Ioc (0:ℝ) (1/2)) :
    ∃ i,r102HalfMid m s=r102HalfMidPin m i := by
  have h : 2*s∈Ioc (0:ℝ) 1 := ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  obtain ⟨i,hi⟩ := r102_grid_cell_exists m h
  change roundTime m (2*s)=r102GridPin m i at hi
  refine ⟨i,?_⟩
  unfold r102HalfMid r102HalfMidPin
  rw [hi]
  unfold r102GridPin
  field_simp

theorem r102_halfMidPins_in_half {β : ℝ} (hb : 0<β) (m : ℕ) :
    ∀ t∈r102HalfMidPins β m,t∈Icc (0:ℝ) (β/2) := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  have i0 : 0≤(i:ℝ) := Nat.cast_nonneg _
  have iN : i.val≤m := by omega
  have i1 : (i:ℝ)≤(m:ℝ) := by exact_mod_cast iN
  have den : 0<2*((m:ℝ)+1) := by positivity
  have a : 0≤r102HalfMidPin m i := div_nonneg (by linarith) den.le
  have b : r102HalfMidPin m i≤1/2 := (div_le_iff₀ den).2 (by
    change (i:ℝ)+1-1/2≤(1/2:ℝ)*(2*((m:ℝ)+1))
    linarith)
  exact ⟨mul_nonneg hb.le a,(mul_le_mul_of_nonneg_left b hb.le).trans_eq (by ring)⟩

theorem r102_halfMid_feature_meas {n : ℕ} (β : ℝ) (m : ℕ) (x : ℝ→Cube n) (i : Fin n) :
    Measurable (fun s=>SK.s (x (β*r102HalfMid m s)) i) := by
  have hm : Measurable (Int.ceil : ℝ→ℤ) := measurable_to_countable fun j=>by
    simpa only [Int.preimage_ceil_singleton] using measurableSet_Ioc
  let f : ℤ→ℝ := fun k=>SK.s (x (β*(((k:ℝ)/((m:ℝ)+1)-1/(2*((m:ℝ)+1)))/2))) i
  exact (measurable_of_countable f).comp (hm.comp ((measurable_const.mul measurable_id).mul_const _))

private theorem misses_affine_AE {n : ℕ} {a b : ℝ} (hb : b≠0) (k : ℕ) (w : Tape n k) :
    ∀ᵐ s ∂r102HalfClock,misses (a+b*s) k w := by
  induction k with
  | zero => exact Eventually.of_forall (fun _=>trivial)
  | succ k ih =>
    change Fin n×ℝ×Tape n k at w
    filter_upwards [r102HalfClock.ae_ne ((w.2.1-a)/b),ih w.2.2] with s hs ht
    refine ⟨?_,ht⟩
    intro bad
    apply hs
    apply (eq_div_iff hb).2
    linarith only [bad,mul_comm b s]

theorem r102_halfMid_actual_path_aelimit {n : ℕ} {β : ℝ} (hb : 0<β) (p : History n) :
    ∀ᵐ s ∂r102HalfClock,
      (∀ᶠ m in atTop,spinPath p (β*r102HalfMid m s)=spinPath p (β*s)) ∧
      (∀ᶠ m in atTop,spinPath p (β-β*r102HalfMid m s)=spinPath p (β-β*s)) := by
  filter_upwards [misses_affine_AE (a:=0) hb.ne' p.count p.tape,
    misses_affine_AE (a:=β) (neg_ne_zero.mpr hb.ne') p.count p.tape] with s h1 h2
  simp only [zero_add] at h1
  rw [neg_mul,← sub_eq_add_neg] at h2
  have c1 : Tendsto (fun m=>β*r102HalfMid m s) atTop (𝓝 (β*s)) :=
    (r102_halfMid_tendsto s).const_mul β
  have c2 : Tendsto (fun m=>β-β*r102HalfMid m s) atTop (𝓝 (β-β*s)) := c1.const_sub β
  exact ⟨c1.eventually (tape_at_regular p.start p.count p.tape h1),
    c2.eventually (tape_at_regular p.start p.count p.tape h2)⟩

theorem r102_reflectClock_measurable : Measurable r102ReflectClock :=
  measurable_const.sub measurable_id

/-- Exact half-clock measure split and its seam convention. -/
theorem r102_clock_half_split :
    clock=r102HalfClock+Measure.map r102ReflectClock r102HalfClock := by
  let e : ℝ ≃ᵐ ℝ := ⟨⟨r102ReflectClock,r102ReflectClock,
    fun s=>by unfold r102ReflectClock; ring,fun s=>by unfold r102ReflectClock; ring⟩,
    r102_reflectClock_measurable,r102_reflectClock_measurable⟩
  let A := Ioc (0:ℝ) (1/2)
  let B := Ico (1/2:ℝ) 1
  have image : e ⁻¹' B=A := by
    ext t
    change (1-t∈Ico (1/2:ℝ) 1) ↔ t∈Ioc (0:ℝ) (1/2)
    simp only [mem_Ico,mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hmp : Measure.map e volume=volume := (volume.measurePreserving_sub_left 1).map_eq
  have c := e.restrict_map volume B
  rw [hmp,image] at c
  change clock = volume.restrict A + Measure.map e (volume.restrict A)
  rw [← c,restrict_Ico_eq_restrict_Ioc]
  have dis : Disjoint A (Ioc (1/2:ℝ) 1) :=
    Set.disjoint_left.mpr (fun _ h k=>not_lt_of_ge h.2 k.1)
  rw [← Measure.restrict_union dis measurableSet_Ioc,
    show A ∪ Ioc (1/2:ℝ) 1=Ioc 0 1 from Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
  rfl

private theorem calendar_bounded_int {P : Type*} [MeasurableSpace P] {μ : Measure P}
    [IsFiniteMeasure μ] {f : P→ℝ} (mf : Measurable f) {B : ℝ}
    (bf : ∀ p,|f p|≤B) : Integrable f μ :=
  (integrable_const B).mono' mf.aestronglyMeasurable
    (Eventually.of_forall fun p=>by simpa only [Real.norm_eq_abs] using bf p)

theorem r102_clock_pair_half_integral {F : ℝ×ℝ→ℝ} (mF : Measurable F)
    {B : ℝ} (bF : ∀ z,|F z|≤B) :
    (∫ z,F z ∂clock2)=∫ z,
      F z+F (z.1,r102ReflectClock z.2)+F (r102ReflectClock z.1,z.2)+
        F (r102ReflectClock z.1,r102ReflectClock z.2) ∂r102HalfClock.prod r102HalfClock := by
  let ν := r102HalfClock
  let ρ := Measure.map r102ReflectClock ν
  have I (μ : Measure (ℝ×ℝ)) [IsFiniteMeasure μ] : Integrable F μ := calendar_bounded_int mF bF
  have hR := r102_reflectClock_measurable
  change (∫ z,F z ∂clock.prod clock)=_
  rw [r102_clock_half_split]
  change (∫ z,F z ∂(ν+ρ).prod (ν+ρ))=_
  rw [Measure.add_prod,Measure.prod_add,Measure.prod_add,integral_add_measure
    ((I _).add_measure (I _)) ((I _).add_measure (I _)),integral_add_measure (I _) (I _),
    integral_add_measure (I _) (I _)]
  have a : (∫ z,F z ∂ν.prod ρ)=∫ z,F (z.1,r102ReflectClock z.2) ∂ν.prod ν := by
    rw [show ν.prod ρ=Measure.map (Prod.map id r102ReflectClock) (ν.prod ν) by
      simpa only [Measure.map_id,ρ] using (Measure.map_prod_map ν ν measurable_id hR),
      integral_map (measurable_id.prodMap hR).aemeasurable mF.aestronglyMeasurable]
    rfl
  have b : (∫ z,F z ∂ρ.prod ν)=∫ z,F (r102ReflectClock z.1,z.2) ∂ν.prod ν := by
    rw [show ρ.prod ν=Measure.map (Prod.map r102ReflectClock id) (ν.prod ν) by
      simpa only [Measure.map_id,ρ] using (Measure.map_prod_map ν ν hR measurable_id),
      integral_map (hR.prodMap measurable_id).aemeasurable mF.aestronglyMeasurable]
    rfl
  have c : (∫ z,F z ∂ρ.prod ρ)=∫ z,F (r102ReflectClock z.1,r102ReflectClock z.2) ∂ν.prod ν := by
    rw [show ρ.prod ρ=Measure.map (Prod.map r102ReflectClock r102ReflectClock) (ν.prod ν) by
      exact (Measure.map_prod_map ν ν hR hR),
      integral_map (hR.prodMap hR).aemeasurable mF.aestronglyMeasurable]
    rfl
  rw [a,b,c]
  have i1 : Integrable (fun z : ℝ×ℝ=>F (z.1,r102ReflectClock z.2)) (ν.prod ν) :=
    calendar_bounded_int (mF.comp (measurable_fst.prodMk (hR.comp measurable_snd))) (fun _=>bF _)
  have i2 : Integrable (fun z : ℝ×ℝ=>F (r102ReflectClock z.1,z.2)) (ν.prod ν) :=
    calendar_bounded_int (mF.comp ((hR.comp measurable_fst).prodMk measurable_snd)) (fun _=>bF _)
  have i3 : Integrable (fun z : ℝ×ℝ=>F (r102ReflectClock z.1,r102ReflectClock z.2)) (ν.prod ν) :=
    calendar_bounded_int (mF.comp ((hR.comp measurable_fst).prodMk (hR.comp measurable_snd))) (fun _=>bF _)
  let F₁ := fun z : ℝ×ℝ=>F (z.1,r102ReflectClock z.2)
  let F₂ := fun z : ℝ×ℝ=>F (r102ReflectClock z.1,z.2)
  let F₃ := fun z : ℝ×ℝ=>F (r102ReflectClock z.1,r102ReflectClock z.2)
  change (∫ z,F z ∂ν.prod ν)+(∫ z,F₁ z ∂ν.prod ν)+
      ((∫ z,F₂ z ∂ν.prod ν)+(∫ z,F₃ z ∂ν.prod ν)) =
    ∫ z,F z+F₁ z+F₂ z+F₃ z ∂ν.prod ν
  rw [MeasureTheory.integral_add (f:=fun z=>F z+F₁ z+F₂ z) (g:=F₃) (((I (ν.prod ν)).add i1).add i2) i3,
    MeasureTheory.integral_add (f:=fun z=>F z+F₁ z) (g:=F₂) ((I (ν.prod ν)).add i1) i2,
    MeasureTheory.integral_add (f:=F) (g:=F₁) (I (ν.prod ν)) i1]
  ring

#print axioms SK.r102_halfMid_actual_path_aelimit
#print axioms SK.r102_clock_half_split
#print axioms SK.r102_clock_pair_half_integral
end SK
