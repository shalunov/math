module
public import SlowSpectra


/-! Cut -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Q P D : Measure ℝ} {m v L C : ℝ}

def cutM (m L t : ℝ) := min (|t|^m) L
theorem cutMnn (m : ℝ) (hl : 0 ≤ L) (x : ℝ) : 0 ≤ cutM m L x :=
  le_min (by positivity) hl
theorem cutMint (Q : Measure ℝ) [IsFiniteMeasure Q] (m : ℝ) (hl : 0 ≤ L) :
    Integrable (cutM m L) Q := by
  refine (integrable_const L).mono' (Measurable.aestronglyMeasurable (by unfold cutM;fun_prop)) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (cutMnn _ hl _)]
  exact min_le_right _ _

theorem uncutM [IsFiniteMeasure Q] (m : ℝ) (h : 0 ≤ C)
    (b : ∀ L : ℝ, 0 ≤ L → (∫ t, cutM m L t ∂Q) ≤ C) :
    HasMoment m Q ∧ moment m Q ≤ C := by
  let f := fun (n : ℕ) t => ENNReal.ofReal (cutM m n t)
  have eq (t : ℝ) : ENNReal.ofReal (|t|^m) = ⨆ n, f n t := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n,e⟩ := exists_nat_ge (|t|^m)
    exact le_iSup_of_le n (by simp [f,cutM,e])
  have j : (∫⁻ t, ENNReal.ofReal (|t|^m) ∂Q) ≤ ENNReal.ofReal C := by
    simp_rw [eq]
    rw [lintegral_iSup (f:=f) (by intro n; unfold f cutM;fun_prop)
      (fun i j q t => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast q)))]
    apply iSup_le
    intro n
    have z : 0 ≤ (n:ℝ) := by positivity
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (cutMint Q m z) (ae_of_all _ (cutMnn _ z))]
    exact ENNReal.ofReal_le_ofReal (b _ z)
  have p (t : ℝ) : 0 ≤ |t|^m := by positivity
  constructor
  · refine ⟨Measurable.aestronglyMeasurable (by fun_prop),?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (p _)] using j.trans_lt ENNReal.ofReal_lt_top
  · rw [moment,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ p) (Measurable.aestronglyMeasurable (by fun_prop))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top j).trans_eq (ENNReal.toReal_ofReal h)

theorem splitM (hm : 0 ≤ m) (hv : 0 < v) (hl : 0 ≤ L) (x y : ℝ) :
    cutM m L (x+y) ≤ (1+1/v)^m * |x|^m + (1+v)^m * cutM m L y := by
  have h : 0 ≤ (1+v)^m := by positivity
  by_cases t : |x| ≤ v*|y|
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [cutM,cutM,mul_min_of_nonneg _ _ h]
    apply le_min
    · rw [← Real.mul_rpow (by positivity) (abs_nonneg _)]
      exact (min_le_left _ _).trans (Real.rpow_le_rpow (abs_nonneg _)
        (by linarith [abs_add_le x y]) hm)
    · exact (min_le_right _ _).trans
        (le_mul_of_one_le_left hl (Real.one_le_rpow (by linarith) hm))
  · apply le_add_of_le_of_nonneg _ (mul_nonneg h (cutMnn _ hl _))
    rw [← Real.mul_rpow (by positivity) (abs_nonneg _)]
    apply (min_le_left _ _).trans (Real.rpow_le_rpow (abs_nonneg _) _ hm)
    have : |y| ≤ 1/v * |x| := by rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hv];nlinarith
    linarith [abs_add_le x y]

end Marked
end
end

/-! CutConv -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Q P D : Measure ℝ} {m v L C : ℝ}

theorem massNN6 (P : Measure ℝ) : 0 ≤ mass P := integral_nonneg fun _ => zero_le_one
theorem momNN6 (m : ℝ) (P : Measure ℝ) : 0 ≤ moment m P :=
  integral_nonneg fun _ => by positivity

theorem cutConvM [IsFiniteMeasure P] [IsFiniteMeasure Q] (hm : 0 ≤ m) (hv : 0 < v)
    (hl : 0 ≤ L) (hp : HasMoment m P) :
    (∫ t, cutM m L t ∂P ∗ Q) ≤ (1+1/v)^m * moment m P * mass Q +
      (1+v)^m * mass P * (∫ t, cutM m L t ∂Q) := by
  have a := (hp.const_mul ((1+1/v)^m)).mul_prod (integrable_const (μ:=Q) (1:ℝ))
  have d := (integrable_const (μ:=P) ((1+v)^m)).mul_prod (cutMint Q m hl)
  rw [Measure.conv,integral_map (by fun_prop)
    (Measurable.aestronglyMeasurable (by unfold cutM;fun_prop))]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => cutMnn _ hl _) (a.add d) ?_).trans ?_
  · filter_upwards with x
    simpa only [Function.comp_apply,Pi.add_apply,mul_one] using splitM hm hv hl x.1 x.2
  · erw [integral_add a d,
      integral_prod_mul (fun x : ℝ => (1+1/v)^m * |x|^m) (fun _ : ℝ => (1:ℝ)),
      integral_prod_mul (fun _ : ℝ => (1+v)^m) (cutM m L), integral_const_mul]
    simp only [moment,mass,integral_const,smul_eq_mul,mul_one]
    exact le_of_eq (by ring)

theorem clampMoment [IsFiniteMeasure P] (hp : HasMoment m P) (hl : 0 ≤ L) :
    (∫ t, cutM m L t ∂P) ≤ moment m P :=
  integral_mono (cutMint P m hl) hp (fun _ => min_le_left _ _)

theorem convMoment [IsFiniteMeasure P] [IsFiniteMeasure Q] (hm : 0 ≤ m) (hp : HasMoment m P)
    (hq : HasMoment m Q) :
    HasMoment m (P ∗ Q) ∧ moment m (P ∗ Q) ≤
      2^m * moment m P * mass Q + 2^m * mass P * moment m Q := by
  have : IsFiniteMeasure (P ∗ Q) := by unfold Measure.conv;infer_instance
  have := massNN6 P
  have := massNN6 Q
  have := momNN6 m Q
  have := momNN6 m P
  refine uncutM m (by positivity) fun L hl => ?_
  have k := cutConvM (Q:=Q) hm zero_lt_one hl hp
  norm_num at k
  exact k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (clampMoment hq hl)
    (mul_nonneg (by positivity) (massNN6 P))))

theorem renewMoment [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure D]
    (hm : 0 ≤ m) (hp : HasMoment m P) (hd : HasMoment m D)
    (eq : Q = P + D ∗ Q) (hv : 0 < v) (t : (1+v)^m * mass D < 1) :
    HasMoment m Q ∧ moment m Q ≤
      (moment m P + (1+1/v)^m * moment m D * mass Q)/(1-(1+v)^m * mass D) := by
  have := momNN6 m P
  have := momNN6 m D
  have := massNN6 Q
  have z := sub_pos.mpr t
  have : IsFiniteMeasure (D ∗ Q) := by unfold Measure.conv;infer_instance
  refine uncutM m (by positivity) fun L hl => ?_
  rw [le_div_iff₀ z]
  have x : (∫ t, cutM m L t ∂Q) =
      (∫ t, cutM m L t ∂P) + ∫ t, cutM m L t ∂D ∗ Q := by
    calc
      _ = (∫ t, cutM m L t ∂(P + D ∗ Q)) := congrArg (fun μ => ∫ t, cutM m L t ∂μ) eq
      _ = _ := integral_add_measure (cutMint _ m hl) (cutMint _ m hl)
  linarith only [x,clampMoment hp hl,cutConvM (Q:=Q) hm hv hl hd]

end Marked
end
end

/-! Uniform -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Q P D : Measure ℝ} {m v L C : ℝ}

theorem uniformRenewM {ι : Type} {P Q : ι → Measure ℝ}
    (fp : ∀ i, IsFiniteMeasure (P i)) (fq : ∀ i, IsFiniteMeasure (Q i))
    [IsFiniteMeasure D] (hm : 0 ≤ m) (hp : UniformMoment P m) (hd : HasMoment m D)
    (eq : ∀ i, Q i = P i + P i ∗ (D ∗ Q i))
    {U θ : ℝ} (hu : 0 ≤ U) (hθ : θ < 1) (bp : ∀ i, mass (P i) ≤ U)
    (bq : ∀ i, mass (Q i) ≤ U) (bd : ∀ i, mass (P i)*mass D ≤ θ) :
    UniformMoment Q m := by
  have c : Continuous (fun x : ℝ => (1+x)^m * θ) := by fun_prop
  obtain ⟨v,hv,b⟩ := (show ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < v ∧ (1+v)^m * θ < 1 from
    Eventually.and self_mem_nhdsWithin
      (c.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hθ)))).exists
  change 0 < v at hv
  change (1+v)^m*θ < 1 at b
  obtain ⟨C,c,w⟩ := hp
  let L := 2^m * C * mass D + 2^m * U * moment m D
  have nn := massNN6 D
  have jj := momNN6 m D
  have l : 0 ≤ L := by unfold L;positivity
  have y := sub_pos.mpr b
  refine ⟨(C + (1+1/v)^m * L * U)/(1-(1+v)^m*θ),by positivity,fun i => ?_⟩
  have a := fp i
  have j := fq i
  have d : IsFiniteMeasure (P i ∗ D) := by unfold Measure.conv;infer_instance
  have z := convMoment hm (w i).1 hd
  have m₁ : moment m (P i ∗ D) ≤ L := by
    apply z.2.trans
    unfold L
    gcongr
    · exact (w i).2
    · exact bp i
  have m₂ : (1+v)^m * mass (P i ∗ D) ≤ (1+v)^m * θ := by
    rw [mass_conv]
    exact mul_le_mul_of_nonneg_left (bd i) (by positivity)
  have E := eq i
  rw [← Measure.conv_assoc] at E
  obtain ⟨f,g⟩ := renewMoment hm (w i).1 z.1 E hv (m₂.trans_lt b)
  refine ⟨f,g.trans ?_⟩
  have := massNN6 (Q i)
  have := momNN6 m (P i ∗ D)
  have := momNN6 m (P i)
  refine div_le_div₀ (by positivity) ?_ y (sub_le_sub_left m₂ 1)
  gcongr
  · exact (w i).2
  · exact bq i

end Marked
end
end


#check Marked.cutMnn
#print axioms Marked.cutMnn
#check Marked.cutMint
#print axioms Marked.cutMint
#check Marked.uncutM
#print axioms Marked.uncutM
#check Marked.splitM
#print axioms Marked.splitM
#check Marked.massNN6
#print axioms Marked.massNN6
#check Marked.momNN6
#print axioms Marked.momNN6
#check Marked.cutConvM
#print axioms Marked.cutConvM
#check Marked.clampMoment
#print axioms Marked.clampMoment
#check Marked.convMoment
#print axioms Marked.convMoment
#check Marked.renewMoment
#print axioms Marked.renewMoment
#check Marked.uniformRenewM
#print axioms Marked.uniformRenewM
