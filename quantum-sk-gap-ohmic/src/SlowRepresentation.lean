module
public import SlowDisk


/-! Fatou -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset

theorem finiteFatou6 {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {f : ℝ → X → ℝ} {g : X → ℝ} {c : ℝ}
    (a : ∀ s, 0 < s → Measurable (f s)) (b : ∀ s, 0 < s → Integrable (f s) ρ)
    (p : ∀ s, 0 < s → ∀ᵐ x ∂ρ, 0 ≤ f s x)
    (q : Measurable g) (r : ∀ᵐ x ∂ρ, 0 ≤ g x)
    (u : ∀ᵐ x ∂ρ, Tendsto (fun s => f s x) (𝓝[>] 0) (𝓝 (g x)))
    (v : Tendsto (fun s => ∫ x, f s x ∂ρ) (𝓝[>] 0) (𝓝 c)) : Integrable g ρ := by
  let t (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have h (n) : 0 < t n := by unfold t;positivity
  have k : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall h⟩
  have e := lintegral_liminf_le (μ:=ρ) (u:=atTop) (fun n => (a _ (h n)).ennreal_ofReal)
  have j : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f (t n) x) ∂ρ) atTop (𝓝 (ENNReal.ofReal c)) :=
    (ENNReal.tendsto_ofReal (v.comp k)).congr fun n =>
      ofReal_integral_eq_lintegral_ofReal (b _ (h n)) (p _ (h n))
  rw [j.liminf_eq] at e
  refine ⟨q.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  apply lt_of_eq_of_lt _ (e.trans_lt ENNReal.ofReal_lt_top)
  apply lintegral_congr_ae
  filter_upwards [r,u] with x z y
  rw [Real.norm_of_nonneg z]
  exact (ENNReal.tendsto_ofReal (y.comp k)).liminf_eq.symm

variable {ρ : Measure Segment6} [IsFiniteMeasure ρ] {c : ℝ}

theorem pk6int {s : ℝ} (h : 0 < s) : Integrable (pk6 s) ρ :=
  (pk6cont h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem pk6end (v : Tendsto (fun s => ∫ x, pk6 s x ∂ρ) (𝓝[>] 0) (𝓝 c))
    (w : Tendsto (fun s => ∫ x, pk6 s x ∂ρ) atTop (𝓝 0)) :
    ∀ᵐ x ∂ρ, 0 < x.val ∧ x.val < 1 := by
  let Z (a : ℝ) (x : Segment6) := if x.val = a then (1:ℝ) else 0
  have i (a) : Integrable (Z a) ρ := by
    apply (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by exact Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const) measurable_const measurable_const))
    filter_upwards with x; unfold Z;split <;> simp
  have p (a) : 0 ≤ᵐ[ρ] Z a := by filter_upwards with x;unfold Z;split <;> simp
  have u : (∫ x, Z 0 x ∂ρ) ≤ 0 := by
    have y := ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α:=ℝ)) : Tendsto id (𝓝[>] 0) (𝓝 (0:ℝ))).pow 2).mul v
    rw [zero_pow (by decide),zero_mul] at y
    apply ge_of_tendsto y
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    simp only [id,← integral_const_mul]
    apply integral_mono (i 0) ((pk6int hs).const_mul _)
    intro x;unfold Z;split
    · next hx => simp [pk6,hx,hs.ne']
    · exact mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one (pk6pos hs x).le)
  have v' : (∫ x, Z 1 x ∂ρ) ≤ 0 := by
    apply ge_of_tendsto w
    filter_upwards [eventually_gt_atTop 0] with s hs
    apply integral_mono (i 1) (pk6int hs)
    intro x;unfold Z;split
    · next hx => simp [pk6,hx]
    · exact div_nonneg zero_le_one (pk6pos hs x).le
  have y (a) (ha : (∫ x, Z a x ∂ρ) ≤ 0) :=
    (integral_eq_zero_iff_of_nonneg_ae (p a) (i a)).mp (le_antisymm ha (integral_nonneg_of_ae (p a)))
  filter_upwards [y _ u,y _ v'] with x hx hy
  simp [Z] at hx hy
  exact ⟨lt_of_le_of_ne x.property.1 (fun e => hx (Subtype.ext e.symm)),lt_of_le_of_ne x.property.2 (fun e => hy (Subtype.ext e))⟩

end Marked
end
end

/-! Disk4 -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset

def fr6 (x : Segment6) := Real.sqrt (x.val/(1-x.val))
def rep6 (ρ : Measure Segment6) :=
  (ρ.withDensity (fun x => ENNReal.ofReal (1/x.val))).map fr6

variable {ρ : Measure Segment6} [IsFiniteMeasure ρ] {c : ℝ}

theorem pk6convert (v : Tendsto (fun s => ∫ x, pk6 s x ∂ρ) (𝓝[>] 0) (𝓝 c))
    (w : Tendsto (fun s => ∫ x, pk6 s x ∂ρ) atTop (𝓝 0)) :
    IsFiniteMeasure (rep6 ρ) ∧ (∀ᵐ x ∂rep6 ρ, 0 < x) ∧
      ∀ s, 0 < s → stieltjes (rep6 ρ) s = ∫ x, pk6 s x ∂ρ := by
  have j := pk6end v w
  have m : Measurable fr6 := by unfold fr6;fun_prop
  have a : Integrable (fun x => 1/x.val) ρ := by
    refine finiteFatou6 (fun _ h => (pk6cont h).measurable) (fun _ h => pk6int h)
      (fun _ h => ae_of_all _ fun x => div_nonneg zero_le_one (pk6pos h x).le)
      (by fun_prop) (ae_of_all _ fun x => div_nonneg zero_le_one x.property.1) ?_ v
    filter_upwards [j] with x hx
    have l : ContinuousAt (fun s => pk6 s x) 0 := by
      unfold pk6;fun_prop (disch:=simpa using hx.1.ne')
    simpa [pk6] using l.continuousWithinAt (s:=Ioi 0) |>.tendsto
  have := isFiniteMeasure_withDensity_ofReal a.hasFiniteIntegral
  refine ⟨by unfold rep6;infer_instance,?_,fun s h => ?_⟩
  · rw [rep6, ae_map_iff m.aemeasurable measurableSet_Ioi,ae_withDensity_iff (by fun_prop)]
    filter_upwards [j] with x hx _
    exact Real.sqrt_pos.mpr (div_pos hx.1 (sub_pos.mpr hx.2))
  · rw [stieltjes,rep6,integral_map m.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [j] with x hx
    have h1 := hx.1
    have h2 := sub_pos.mpr hx.2
    have h3 := pk6pos h x
    simp only [fr6,pk6,Real.sq_sqrt (div_nonneg h1.le h2.le),smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg zero_le_one h1.le)]
    field_simp
    ring

theorem positiveReal6 {g : ℂ → ℂ} {f : ℝ → ℝ}
    (h : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ g z)
    (a : ∀ z : ℂ, 0 < z.re → 0 ≤ (g z).re)
    (e : ∀ s : ℝ, 0 < s → (g s).re / s = f s)
    (v : Tendsto f (𝓝[>] 0) (𝓝 c)) (w : Tendsto f atTop (𝓝 0)) :
    ∃ τ : Measure ℝ, IsFiniteMeasure τ ∧ (∀ᵐ x ∂τ, 0 < x) ∧
      ∀ s, 0 < s → stieltjes τ s = f s := by
  obtain ⟨q,fin,u⟩ := disk6lim h a
  have j (s : ℝ) (hs : 0 < s) := (u _ hs).trans (e _ hs)
  obtain ⟨i,m,t⟩ := pk6convert (ρ:=q) (v.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs;exact (j s hs).symm))
    (w.congr' (by filter_upwards [eventually_gt_atTop 0] with s hs;exact (j s hs).symm))
  exact ⟨_,i,m,fun s hs => (t _ hs).trans (j _ hs)⟩

end Marked
end
end


#check Marked.finiteFatou6
#print axioms Marked.finiteFatou6
#check Marked.pk6int
#print axioms Marked.pk6int
#check Marked.pk6end
#print axioms Marked.pk6end
#check Marked.pk6convert
#print axioms Marked.pk6convert
#check Marked.positiveReal6
#print axioms Marked.positiveReal6
