module
public import SlowTests


/-! Average -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (γ i)] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {f g : ℝ → ℝ} {U : ℝ}

theorem stI6 (σ : Measure ℝ) [IsFiniteMeasure σ] {s : ℝ} (h : 0 < s) :
    Integrable (fun w => w^2/(w^2+s^2)) σ := by
  apply (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards with w
  rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  nlinarith

theorem stB6 (σ : Measure ℝ) [IsFiniteMeasure σ] {s : ℝ} (h : 0 < s) :
    ‖stieltjes σ s‖ ≤ mass σ := by
  have e := csBound6 (σ:=σ) (z:=(s:ℂ)) h
  rw [csAxis,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h,Complex.ofReal_re,div_self h.ne',mul_one] at e
  exact e

theorem resBridge6 (σ : Measure ℝ) [IsFiniteMeasure σ] {r : ℝ} (h : 0 ≤ r) :
    test6 σ (Passive.resolvent 0 r) =
    (1/(1+r))*mass σ + (r/(1+r))*stieltjes σ (Real.sqrt (1+r)) := by
  rw [test6,mass,stieltjes,←integral_const_mul,←integral_const_mul,
    ←integral_add ((integrable_const _).const_mul _) ((stI6 σ (show 0 < Real.sqrt (1+r) by positivity)).const_mul _)]
  apply integral_congr_ae
  filter_upwards with w
  rw [Passive.resolvent,max_eq_left (coRange6 w).1,pow_zero,co6,Real.sq_sqrt (by positivity)]
  rw [show 1+r*(1/(1+w^2)) = (1+w^2+r)/(1+w^2) by field_simp]
  rw [show w^2+(1+r) = 1+w^2+r by ring]
  field_simp;ring

theorem resMean6 (a : ∀ i, mass (γ i) ≤ U) (h : Measurable (fun i => mass (γ i)))
    (e : (∫ i, mass (γ i) ∂ν) = mass σ)
    (m : ∀ s, Measurable (fun i => stieltjes (γ i) s))
    (l : ∀ s, (∫ i, stieltjes (γ i) s ∂ν) = stieltjes σ s) (c : Continuous f) :
    av6 ν γ σ f := by
  refine avAll6 a (fun r p => ?_) c
  have b : Integrable (fun i => mass (γ i)) ν := (integrable_const U).mono'
    h.aestronglyMeasurable (ae_of_all _ fun i => by rw [Real.norm_of_nonneg (massNN6 _)];exact a i)
  have v : Integrable (fun i => stieltjes (γ i) (Real.sqrt (1+r))) ν :=
    (integrable_const U).mono' (m _).aestronglyMeasurable
      (ae_of_all _ fun i => (stB6 _ (by positivity)).trans (a i))
  unfold av6
  simp_rw [resBridge6 _ p]
  refine ⟨by fun_prop,?_⟩
  rw [integral_add (b.const_mul _) (v.const_mul _),integral_const_mul,integral_const_mul,e,l]

end Marked
end
end

/-! ComplexAvg -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (γ i)] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {f g : ℝ → ℝ} {U : ℝ}

def rc6 (z : ℂ) (x : ℝ) : ℂ := (1-(x:ℂ))/(1-x+z*x)

theorem rc6cont {z : ℂ} (h : 0 < z.im) : Continuous (rc6 z) := by
  have j (x : ℝ) : 1-(x:ℂ)+z*x ≠ 0 := by
    intro e
    have q := congrArg Complex.im e
    simp [h.ne'] at q
    simp [q] at e
  exact Continuous.div (by fun_prop) (by fun_prop) j

theorem rc6id (z : ℂ) (w : ℝ) : rc6 z (co6 w) = rk6 z w := by
  unfold rc6 co6 rk6
  push_cast
  have b : (1:ℂ)+(w:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : 1+w^2 ≠ 0)
  rw [show (1:ℂ)-1/(1+(w:ℂ)^2) = (w:ℂ)^2/(1+(w:ℂ)^2) by field_simp;ring,
    ←mul_div_assoc,← add_div,mul_one,div_div_div_cancel_right₀ b]

theorem rc6test (σ : Measure ℝ) [IsFiniteMeasure σ] {z : ℂ} (h : 0 < z.im) :
    (cs σ z).re = test6 σ (fun x => (rc6 z x).re) ∧
    (cs σ z).im = test6 σ (fun x => (rc6 z x).im) := by
  have i : Integrable (rk6 z) σ := by
    obtain ⟨C,b⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((rc6cont h).continuousOn (s:=Set.Icc (0:ℝ) 1))
    refine (integrable_const C).mono' (Measurable.aestronglyMeasurable (by unfold rk6;fun_prop))
      (ae_of_all _ fun w => ?_)
    rw [←rc6id];exact b _ (coRange6 w)
  unfold test6
  simp_rw [rc6id]
  exact ⟨(reInt6 i).symm,(imInt6 i).symm⟩

theorem rc6avg (a : ∀ i, mass (γ i) ≤ U)
    (v : ∀ f, Continuous f → av6 ν γ σ f) {z : ℂ} (h : 0 < z.im) :
    Integrable (fun i => cs (γ i) z) ν ∧ (∫ i, cs (γ i) z ∂ν) = cs σ z := by
  have r := v _ (Complex.continuous_re.comp (rc6cont h))
  have l := v _ (Complex.continuous_im.comp (rc6cont h))
  have b := aveTestI6 (ν:=ν) a (Complex.continuous_re.comp (rc6cont h)) r.1
  have c := aveTestI6 (ν:=ν) a (Complex.continuous_im.comp (rc6cont h)) l.1
  have i : Integrable (fun i => cs (γ i) z) ν := by
    apply (b.ofReal.add (c.ofReal.mul_const Complex.I)).congr
    filter_upwards with x
    change (↑(test6 (γ x) _) : ℂ) + ↑(test6 (γ x) _)*Complex.I = _
    simp only [Function.comp_def]
    rw [← (rc6test _ h).1,← (rc6test _ h).2,Complex.re_add_im]
  refine ⟨i,Complex.ext ?_ ?_⟩
  · rw [←reInt6 i];simp_rw [(rc6test _ h).1];exact r.2
  rw [←imInt6 i];simp_rw [(rc6test _ h).2];exact l.2

end Marked
end
end

/-! Mean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α B U : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
  {σ τ γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)] [∀ i, IsFiniteMeasure (τ i)]
  [∀ i, IsFiniteMeasure (γ i)]

structure Conditional6 (γ : H → Measure ℝ) (G : H → ℝ → ℝ) : Prop where
  pos : ∀ i, ∀ᵐ w ∂γ i, 0 < w
  mass : ∀ i, Transfer.mass (γ i) = susc G i
  axis : ∀ i s, stieltjes (γ i) s = mc (dm (G i)) s

def cond6 (γ : H → Measure ℝ) (z : ℂ) (i : H) := cs (γ i) z

omit [IsProbabilityMeasure ν] [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (σ i)] in
theorem makeCond6 (d : Base6 μ ν G K N σ α U) :
    ∃ γ : H → Measure ℝ, (∀ i, IsFiniteMeasure (γ i)) ∧ Conditional6 γ G := by
  choose γ fi p m l using fun i => specStat6 (d.gs i) (d.stat.gi i)
  exact ⟨_,fi,p,m,l⟩

omit [∀ i, IsFiniteMeasure (σ i)] in
theorem mean6 (d : Base6 μ ν G K N σ α U) (g : Conditional6 γ G)
    (z : ℂ) (h : 0 < z.im) :
    Integrable (cond6 γ z) ν ∧ (∫ i, cond6 γ z i ∂ν) = Passive.response μ z := by
  obtain ⟨fin,e,v⟩ := stat6axis d.a.positive d.st.time
  have p (i) := (g.mass i).trans_le (d.u i)
  rw [←stat6complex d.a.positive]
  apply rc6avg p _ h
  intro f hf
  apply resMean6 p _ _ _ _ hf
  · simp_rw [g.mass];exact d.st.meas
  · simp_rw [g.mass,e];exact d.st.mean.symm
  · intro s
    have m : Measurable (Function.uncurry (fun i t => Real.cos (s*t)*G i t)) :=
      (show Measurable (fun x : H × ℝ => Real.cos (s*x.2)) by fun_prop).mul d.stat.joint
    simp_rw [g.axis,mc,dm_int (spectral_basic (d.gs _)).1 (d.stat.nn _)]
    exact m.stronglyMeasurable.integral_prod_right.measurable
  · intro s
    simp_rw [g.axis,v]
    rw [cos_average d.stat (make_static d.stat d.st.bound (ae_of_all _ d.u)).2,
      mc,dm_int (spectral_basic ⟨μ,by infer_instance,d.a.positive,rfl⟩).1 (line_nn _)]

end Marked
end
end

#print Marked.Conditional6
#check Marked.stI6
#print axioms Marked.stI6
#check Marked.stB6
#print axioms Marked.stB6
#check Marked.resBridge6
#print axioms Marked.resBridge6
#check Marked.resMean6
#print axioms Marked.resMean6
#check Marked.rc6cont
#print axioms Marked.rc6cont
#check Marked.rc6id
#print axioms Marked.rc6id
#check Marked.rc6test
#print axioms Marked.rc6test
#check Marked.rc6avg
#print axioms Marked.rc6avg
#check Marked.makeCond6
#print axioms Marked.makeCond6
#check Marked.mean6
#print axioms Marked.mean6
