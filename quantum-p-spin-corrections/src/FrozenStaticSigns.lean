module

public import FrozenSectorEnergy

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical Topology
namespace Paper3.FrozenShort
open Paper3.Lap Paper3.Cut Paper3.Thermo Paper3.Interp Paper3.UnfrozenUpper
variable {n : ℕ}

theorem static_shape_sign {L : ℝ} (hL : 0<L) {w : Paper3.Loop} (hf : shape L w=w) (hw : w.2.1=0) :
    w.1=true := by
  have ho : orient L w=true := hf ▸ (shape_positive L w).1
  have hb : balance L w = L*Paper3.Thermo.pm w.1 := by
    unfold balance
    have hh (t : ℝ) : Paper3.value w t=w.1 := by simp [Paper3.value,hw]
    simp_rw [hh]
    change (∫ _,Paper3.Thermo.pm w.1 ∂clockMeasure L)=_
    rw [integral_const,smul_eq_mul,clock_length hL.le]
  by_contra hy
  have hF : w.1=false := by cases h : w.1 <;> simp [h] at hy ⊢
  have hN : balance L w= -L := by simp [hb,hF,Paper3.Thermo.pm]
  have hB : orient L w=false := by simp [orient,hN,hF,not_lt.mpr hL.le]
  rw [hB] at ho
  contradiction

theorem normalized_shape_static_ae {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ) :
    ∀ᵐ w ∂law (shapeProb L Γ) n, ∀ i, (w i).2.1=0 → (w i).1=true := by
  letI := shape_probability hL.le hΓ
  have hb : ∀ᵐ z ∂shapeProb L Γ, z.2.1=0 → z.1=true :=
    (shape_fixed_ae L Γ).mono (fun _ hw => static_shape_sign hL hw)
  exact Filter.eventually_all.mpr (fun i =>
    (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n=>shapeProb L Γ) (i:=i)).eventually hb)

theorem empirical_sign_of_static (hn : 0<n) (w : Paper3.Paths n)
    (hw : ∀ i,(w i).2.1=0 → (w i).1=true)
    (ha : (Paper3.Cut.active w:ℝ)≤(n:ℝ)/2) (t : ℝ) :
    0≤(∑ i,sourceSign (w i) t)/(n:ℝ) := by
  have hh (i : Fin n) : 1-2*moving (w i)≤sourceSign (w i) t := by
    by_cases h₀ : (w i).2.1=0
    · have h := hw i h₀
      simp [moving,h₀,sourceSign,Paper3.Thermo.pm,Paper3.value,h]
    · have h : 0<(w i).2.1 := Nat.pos_of_ne_zero h₀
      cases hv : Paper3.value (w i) t <;> norm_num [moving,h,sourceSign,Paper3.Thermo.pm,hv]
  have hs := sum_le_sum (fun i (_ : i ∈ Finset.univ) => hh i)
  have hg : (∑ i : Fin n, ((1:ℝ)-2*moving (w i))) = (n:ℝ)-2*Paper3.Cut.active w := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    have he := total_moving w
    unfold Paper3.Thermo.total at he
    norm_num [he]
  rw [hg] at hs
  exact div_nonneg (by linarith) (Nat.cast_nonneg n)

def positiveStaticSet (n : ℕ) : Set (Paper3.Paths n) :=
  {w | ∀ i, (w i).2.1=0 → (w i).1=true}

theorem positiveStaticSet_meas (n : ℕ) : MeasurableSet (positiveStaticSet n) := by
  unfold positiveStaticSet
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hT := (measurableSet_eq_fun (f:=(fun w : Paper3.Paths n=>(w i).2.1))
    (measurable_pi_apply i).snd.fst (measurable_const (a:=0))).compl
  have hS := measurableSet_eq_fun (f:=(fun w : Paper3.Paths n=>(w i).1))
    (measurable_fst.comp (measurable_pi_apply i)) (measurable_const (a:=true))
  convert hT.union hS using 1
  ext w
  simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_setOf_eq]
  tauto

theorem positiveStaticSet_ae {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ) :
    ∀ᵐ w ∂law (shapeProb L Γ) n, w ∈ positiveStaticSet n :=
  normalized_shape_static_ae hL hΓ

theorem crop_sign_of_support (hn : 0<n) (p : ℕ) {L d e : ℝ} (hd : d≤1/2)
    {w : Paper3.Paths n} (hw : w∈positiveStaticSet n)
    (hE : w ∈ Paper3.OpenGlue.warmFeatureCrop p L d e) (t : ℝ) :
    0≤(∑ i,sourceSign (w i) t)/(n:ℝ) := by
  have hN : 0≤(n:ℝ) := Nat.cast_nonneg n
  have he : (Paper3.Cut.active w:ℝ) ≤ (n:ℝ)*d := hE.1
  exact empirical_sign_of_static hn w hw (by linarith [he,mul_le_mul_of_nonneg_left hd hN]) t

theorem normalized_crop_sign_ae (hn : 0<n) (p : ℕ) {L Γ d e : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (hd : d≤1/2) :
    ∀ᵐ w ∂law (shapeProb L Γ) n, w ∈ Paper3.OpenGlue.warmFeatureCrop p L d e →
      ∀ t, 0≤(∑ i,sourceSign (w i) t)/(n:ℝ) := by
  filter_upwards [normalized_shape_static_ae hL hΓ (n:=n)] with w hw
  intro hE t
  have hN : 0≤(n:ℝ) := Nat.cast_nonneg n
  have he : (Paper3.Cut.active w:ℝ) ≤ (n:ℝ)*d := hE.1
  exact empirical_sign_of_static hn w hw
    (by linarith [he,mul_le_mul_of_nonneg_left hd hN]) t

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.normalized_crop_sign_ae
