module
public import ResolvedSign


/-! Ray -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}
open scoped ComplexConjugate
variable {u c : ℂ}

def ray6 (z : ℂ) (r : ℝ) := ((r:ℂ)*z)^2
def angle6 (z : ℂ) := ‖z‖/z.re
def quad6 (z : ℂ) := 0 < z.re ∧ 0 < z.im
theorem rayPos6 (h : 0 < z.re) (b : 0 < r) : 0 < ((r:ℂ)*z).re := by simp [mul_pos b h]
theorem sqUp6 (h : quad6 z) : 0 < (z^2).im := by
  rw [sq,Complex.mul_im];exact add_pos (mul_pos h.1 h.2) (mul_pos h.2 h.1)
theorem rayUp6 (h : quad6 z) (b : 0 < r) : 0 < (ray6 z r).im :=
  sqUp6 ⟨rayPos6 h.1 b,by simp [mul_pos b h.2]⟩
theorem rayAngle6 (z : ℂ) (b : 0 < r) :
    angle6 (r*z) = angle6 z := by
  simp [angle6,Complex.norm_real,abs_of_pos b,mul_div_mul_left _ _ b.ne']
theorem boundRay6 [IsFiniteMeasure σ] (h : 0 < z.re) (b : 0 < r) :
    ‖cs σ (ray6 z r)‖ ≤ mass σ * angle6 z := by
  rw [←rayAngle6 z b];exact csBound6 (rayPos6 h b)

theorem rayLimit6 (z : ℂ) : Tendsto (ray6 z) (𝓝[>] 0) (𝓝 0) := by
  have c : Continuous (ray6 z) := by unfold ray6;fun_prop
  simpa [ray6] using (c.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
theorem csLimit6 [IsFiniteMeasure σ] (p : ∀ᵐ w ∂σ, 0 < w) (h : 0 < z.re) :
    Tendsto (fun r => cs σ (ray6 z r)) (𝓝[>] 0) (𝓝 (mass σ:ℂ)) := by
  rw [mass,←integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence (μ:=σ) (F:=fun r => rk6 (ray6 z r))
    (fun _ => angle6 z) (Eventually.of_forall fun _ => Measurable.aestronglyMeasurable
      (by unfold rk6;fun_prop)) ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with r b
    rw [←rayAngle6 z (show 0 < r from b)];exact ae_of_all _ (rb6 (rayPos6 h b))
  filter_upwards [p] with w hw
  have a : (w:ℂ)^2 ≠ 0 := by exact_mod_cast (sq_pos_of_pos hw).ne'
  have e := (tendsto_const_nhds (x:=(w:ℂ)^2)).div
    ((tendsto_const_nhds (x:=(w:ℂ)^2)).add (rayLimit6 z)) (by simpa using a)
  simp only [add_zero,div_self a] at e
  rw [Complex.ofReal_one];exact e

theorem defRay6 (h : 0 < z.re) (b : 0 < r) (a : 0 < s) :
    ‖((s:ℂ)^2+ray6 z r)⁻¹‖ ≤ angle6 z*(1/s^2) := by
  rw [←rayAngle6 z b,norm_inv,angle6,←div_eq_mul_one_div]
  have u := rb6 (rayPos6 h b) s
  rw [rk6,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at u
  rw [le_div_iff₀ (sq_pos_of_pos a),mul_comm,←div_eq_mul_inv]
  exact u

theorem defLimit6 [IsFiniteMeasure σ] (p : ∀ᵐ w ∂σ, 0 < w) (h : 0 < z.re)
    (j : HasMoment 2 (proper σ)) :
    Tendsto (fun r => defect6 σ (ray6 z r)) (𝓝[>] 0) (𝓝 (T6 σ:ℂ)) := by
  rw [T6,←integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun _ => Measurable.aestronglyMeasurable
      (by fun_prop)) ?_ ((invT6 p j).const_mul (angle6 z)) ?_
  · filter_upwards [self_mem_nhdsWithin] with r b
    filter_upwards [p] with w a;exact defRay6 h b a
  filter_upwards [p] with w hw
  have a : (w:ℂ)^2 ≠ 0 := by exact_mod_cast (sq_pos_of_pos hw).ne'
  have e := ((tendsto_const_nhds (x:=(w:ℂ)^2)).add (rayLimit6 z)).inv₀ (by simpa using a)
  simp only [add_zero] at e
  push_cast;rw [one_div];exact e

end Marked
end
end

/-! Ray2 -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H}
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α B U : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
  {σ τ γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (τ i)]
  [∀ i, IsFiniteMeasure (γ i)]
variable (d : Base6 μ ν G K N σ α U) (g : Conditional6 γ G)
    (l : Slow6 G K N μ α U σ τ)
variable {z : ℂ} {r : ℝ}
theorem angleNN6 (h : 0 < z.re) : 0 ≤ angle6 z := div_nonneg (norm_nonneg _) h.le

theorem defBound6 {σ : Measure ℝ} [IsFiniteMeasure σ] (p : ∀ᵐ w ∂σ, 0 < w)
    (h : 0 < z.re) (b : 0 < r) (j : HasMoment 2 (proper σ)) :
    ‖defect6 σ (ray6 z r)‖ ≤ angle6 z * half (proper σ) := by
  rw [←diffT6 p j,T6,←integral_const_mul]
  exact norm_integral_le_of_norm_le ((invT6 p j).const_mul _)
    (p.mono fun w a => defRay6 h b a)

include d
theorem SBound6 (h : 0 < z.re) (b : 0 < r) :
    ‖Passive.response μ (ray6 z r)‖ ≤ chi6 μ * angle6 z := by
  obtain ⟨i,a⟩ := statData6 d
  rw [←stat6complex d.a.positive,←a];exact boundRay6 h b
theorem SLimit6 (h : 0 < z.re) :
    Tendsto (fun r => Passive.response μ (ray6 z r)) (𝓝[>] 0) (𝓝 (chi6 μ:ℂ)) := by
  obtain ⟨i,a⟩ := statData6 d
  simp_rw [←stat6complex d.a.positive,←a]
  exact csLimit6 (stat6pos d.a.positive) h
include g
omit [IsFiniteMeasure μ] in
theorem FBound6 (h : 0 < z.re) (b : 0 < r) (i : H) :
    ‖cond6 γ (ray6 z r) i‖ ≤ U * angle6 z :=
  (boundRay6 h b).trans (mul_le_mul_of_nonneg_right ((g.mass i).trans_le (d.u i)) (angleNN6 h))
omit d [MeasurableSpace H] in
theorem FLimit6 (h : 0 < z.re) (i : H) :
    Tendsto (fun r => cond6 γ (ray6 z r) i) (𝓝[>] 0) (𝓝 (susc G i:ℂ)) := by
  rw [←g.mass];exact csLimit6 (g.pos i) h

def target6 (σ : H → Measure ℝ) (G : H → ℝ → ℝ) (N : ℝ → ℝ) (i : H) :=
  susc G i ^ 2 * (slope (proper (σ i)) + half (dm N))

include l
theorem MLimit6 (h : quad6 z) (i : H) :
    Tendsto (fun r => modified6 μ α G γ (ray6 z r) i) (𝓝[>] 0) (𝓝 (target6 σ G N i:ℂ)) := by
  obtain ⟨_,_,q⟩ := l.second
  have j := defLimit6 (l.rem i).1 h.1 (q i).1
  have f := FLimit6 g h.1 i
  have s := SLimit6 d h.1
  let c := gain6 α (chi6 μ) (susc G i)
  have w : Tendsto (fun r => factor6 α (susc G i) (delta6 μ (ray6 z r))) (𝓝[>] 0) (𝓝 1) := by
    have t := (((tendsto_const_nhds (x:=(chi6 μ:ℂ))).sub s).const_mul (α:ℂ)).mul_const (susc G i:ℂ)
    simpa only [factor6,delta6,sub_self,mul_zero,zero_mul,add_zero] using t.const_add 1
  have t := ((w.const_mul (c:ℂ)).mul (((s.const_mul (α:ℂ)).mul f).const_add 1)).mul j
  have b : (c:ℂ)*1*(1+α*(chi6 μ:ℂ)*susc G i)*T6 (τ i) = (target6 σ G N i:ℂ) := by
    unfold target6;rw [←l.value];unfold c gain6;push_cast;ring
  rw [b] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r b
  exact (modFormula6 d g l i _ (rayUp6 h b)).2.symm

end Marked
end
end

/-! Ray3 -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H}
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α B U : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
  {σ τ γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (τ i)]
  [∀ i, IsFiniteMeasure (γ i)]
variable (d : Base6 μ ν G K N σ α U) (g : Conditional6 γ G)
    (l : Slow6 G K N μ α U σ τ)

include d g l
theorem MBound6 {z : ℂ} (h : quad6 z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → ∀ i, ‖modified6 μ α G γ (ray6 z r) i‖ ≤ C := by
  obtain ⟨D,a,y⟩ := l.second
  have j := d.bath.ha
  have k := chiNN6 μ
  have v := d.st.bound
  have w := angleNN6 h.1
  let X := chi6 μ*angle6 z
  have x : 0 ≤ X := mul_nonneg k w
  refine ⟨gain6 α (chi6 μ) U * (1+α*(chi6 μ+X)*U) *
    (1+α*X*(U*angle6 z))*(angle6 z*D),by unfold gain6;positivity,fun r b i => ?_⟩
  have t := SBound6 d h.1 b
  have u := gNN6 d i
  have p : ‖delta6 μ (ray6 z r)‖ ≤ chi6 μ+X := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k]
    exact add_le_add le_rfl t
  have q : ‖factor6 α (susc G i) (delta6 μ (ray6 z r))‖ ≤ 1+α*(chi6 μ+X)*U := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg j,abs_of_nonneg u]
    gcongr;exact d.u i
  have f := FBound6 d g h.1 b i
  have o : ‖1+(α:ℂ)*Passive.response μ (ray6 z r)*cond6 γ (ray6 z r) i‖ ≤
      1+α*X*(U*angle6 z) := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg j]
    gcongr
  have m := (defBound6 (l.rem i).1 h.1 b (y i).1).trans
    (mul_le_mul_of_nonneg_left (halfBound6 a (y i).2) w)
  rw [(modFormula6 d g l i _ (rayUp6 h b)).2]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gainPos6 d i)]
  unfold gain6
  gcongr
  exact d.u i

end Marked
end
end


#check Marked.rayPos6
#print axioms Marked.rayPos6
#check Marked.sqUp6
#print axioms Marked.sqUp6
#check Marked.rayUp6
#print axioms Marked.rayUp6
#check Marked.rayAngle6
#print axioms Marked.rayAngle6
#check Marked.boundRay6
#print axioms Marked.boundRay6
#check Marked.rayLimit6
#print axioms Marked.rayLimit6
#check Marked.csLimit6
#print axioms Marked.csLimit6
#check Marked.defRay6
#print axioms Marked.defRay6
#check Marked.defLimit6
#print axioms Marked.defLimit6
#check Marked.angleNN6
#print axioms Marked.angleNN6
#check Marked.defBound6
#print axioms Marked.defBound6
#check Marked.SBound6
#print axioms Marked.SBound6
#check Marked.SLimit6
#print axioms Marked.SLimit6
#check Marked.FBound6
#print axioms Marked.FBound6
#check Marked.FLimit6
#print axioms Marked.FLimit6
#check Marked.MLimit6
#print axioms Marked.MLimit6
#check Marked.MBound6
#print axioms Marked.MBound6
