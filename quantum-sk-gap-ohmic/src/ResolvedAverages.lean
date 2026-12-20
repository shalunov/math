module
public import ResolvedRays


/-! Bars -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α B U : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
  {σ τ γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (τ i)]
  [∀ i, IsFiniteMeasure (γ i)]
variable (d : Base6 μ ν G K N σ α U) (g : Conditional6 γ G)
    (l : Slow6 G K N μ α U σ τ)
variable {z : ℂ}

def ave6 (ν : Measure H) (G : H → ℝ → ℝ) (k : ℕ) (f : H → ℂ) :=
  ∫ i, (susc G i:ℂ)^k*f i ∂ν
def um6 (ν : Measure H) (G : H → ℝ → ℝ) (k : ℕ) := ∫ i, susc G i ^ k ∂ν
def fbAvg6 (ν : Measure H) (G : H → ℝ → ℝ) (γ : H → Measure ℝ) (k : ℕ) (z : ℂ) :=
  ave6 ν G k (cond6 γ z)
def mbAvg6 (ν : Measure H) (μ : Measure ℝ) (α : ℝ) (G : H → ℝ → ℝ) (γ : H → Measure ℝ)
    (k : ℕ) (z : ℂ) := ave6 ν G k (modified6 μ α G γ z)

structure Below6 (f : ℂ → ℂ) (c : ℝ) : Prop where
  diff : ∀ z, quad6 z → DifferentiableAt ℂ (fun x => f (x^2)) z
  sign : ∀ z, 0 < z.im → (f z).im ≤ 0
  lim : ∀ z, quad6 z → Tendsto (fun r => f (ray6 z r)) (𝓝[>] 0) (𝓝 (c:ℂ))

include d
omit [IsFiniteMeasure μ] [IsProbabilityMeasure ν] in
theorem uBound6 (i : H) (k : ℕ) : ‖(susc G i:ℂ)^k‖ ≤ U^k := by
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gNN6 d i)]
  exact pow_le_pow_left₀ (gNN6 d i) (d.u i) _

omit [IsFiniteMeasure μ] in
theorem intU6 (k : ℕ) : Integrable (fun i => (susc G i:ℂ)^k) ν :=
  (integrable_const _).mono' (((Complex.continuous_ofReal.measurable.comp d.st.meas).pow_const k).aestronglyMeasurable)
    (ae_of_all _ (fun i => uBound6 d i k))

omit [IsFiniteMeasure μ] in
theorem intAve6 (k : ℕ) {f : H → ℂ} (h : Integrable f ν) :
    Integrable (fun i => (susc G i:ℂ)^k*f i) ν :=
  h.bdd_mul (intU6 d k).aestronglyMeasurable (ae_of_all _ (fun i => uBound6 d i k))

omit [IsFiniteMeasure μ] in
theorem aveSign6 (k : ℕ) {f : H → ℂ} (h : Integrable f ν)
    (p : ∀ i, (f i).im ≤ 0) : (ave6 ν G k f).im ≤ 0 := by
  rw [ave6,←imInt6 (intAve6 d k h)]
  apply integral_nonpos
  intro i
  change ((susc G i:ℂ)^k*f i).im ≤ 0
  rw [←Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (gNN6 d i) _) (p _)

omit [IsFiniteMeasure μ] in
theorem aveLim6 (k : ℕ) {f : ℂ → H → ℂ} {y : H → ℝ} (h : quad6 z)
    (i : ∀ x : ℂ, 0 < x.im → Integrable (f x) ν)
    (p : ∀ t, Tendsto (fun r => f (ray6 z r) t) (𝓝[>] 0) (𝓝 (y t:ℂ)))
    {C : ℝ} (b : ∀ r : ℝ, 0 < r → ∀ t, ‖f (ray6 z r) t‖ ≤ C) :
    Tendsto (fun r => ave6 ν G k (f (ray6 z r))) (𝓝[>] 0)
      (𝓝 ((∫ t, susc G t ^ k * y t ∂ν : ℝ):ℂ)) := by
  rw [←integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => U^k*C) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with r u
    exact (intAve6 d k (i _ (rayUp6 h u))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r u
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul (uBound6 d t k) (b _ u t) (norm_nonneg _) (pow_nonneg d.st.bound _)
  filter_upwards with t
  push_cast
  exact (p t).const_mul _

end Marked
end
end

/-! BarF -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α B U : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
  {σ τ γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (τ i)]
  [∀ i, IsFiniteMeasure (γ i)]
variable (d : Base6 μ ν G K N σ α U) (g : Conditional6 γ G)
    (l : Slow6 G K N μ α U σ τ)
variable {z : ℂ}

theorem csSlope6 {σ : Measure ℝ} [IsFiniteMeasure σ] {x : ℂ}
    (a : 0 < z.re) (b : 0 < x.re) (q : x ≠ z) :
    ‖_root_.slope (fun y => cs σ (y^2)) z x‖ ≤ slopeB6 z x * mass σ := by
  have j := (slopeInt6 (ρ:=σ) (F:=fun y => rk6 (y^2)) (ri6 a) (ri6 b)).2
  rw [mass6]
  unfold cs
  rw [show _root_.slope (fun y => ∫ w, (w:ℂ)^2 / ((w:ℂ)^2 + y^2) ∂σ) z x =
    ∫ w, _root_.slope (fun y => rk6 (y^2) w) z x ∂σ from j]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun w => rk6slope a w x b q)

theorem nearQ6 (h : quad6 z) : ∀ᶠ x in 𝓝[≠] z, quad6 x :=
  ((Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h.1)).and
    (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h.2))).filter_mono nhdsWithin_le_nhds

include d
omit [IsProbabilityMeasure ν] in
theorem belowS6 : Below6 (Passive.response μ) (chi6 μ) := by
  have := (statData6 d).1
  refine ⟨fun x v => ?_,fun x v => ?_,fun x v => SLimit6 d v.1⟩
  · simp_rw [←stat6complex d.a.positive];exact csDiff6 v.1
  rw [←stat6complex d.a.positive];exact csSign6 v

include g
theorem belowF6 (k : ℕ) : Below6 (fbAvg6 ν G γ k) (um6 ν G (k+1)) := by
  have h (x : ℂ) (v : 0 < x.im) := (mean6 d g x v).1
  refine ⟨fun x v => ?_,fun x v => aveSign6 d k (h x v) (fun _ => csSign6 v),fun x v => ?_⟩
  · let F := fun (x : ℂ) i => (susc G i:ℂ)^k*cond6 γ (x^2) i
    apply diffInt6 (F:=F) (intAve6 d k (h _ (sqUp6 v)))
      ((nearQ6 v).mono fun _ y => intAve6 d k (h _ (sqUp6 y)))
      (fun i => (csDiff6 (σ:=γ i) v.1).const_mul _) (B:=U^k*((slopeB6 x x+1)*U))
    filter_upwards [slopeB6le v.1,self_mem_nhdsWithin] with y w n
    intro i
    have r : _root_.slope (fun z => F z i) x y =
        (susc G i:ℂ)^k*_root_.slope (fun z => cs (γ i) (z^2)) x y := by
      simp only [slope_def_field,F,cond6];ring
    rw [r,norm_mul]
    apply mul_le_mul (uBound6 d i k) _ (norm_nonneg _) (pow_nonneg d.st.bound _)
    have a : 0 ≤ slopeB6 x x := by unfold slopeB6;have := v.1;positivity
    exact (csSlope6 v.1 w.1 n).trans (mul_le_mul w.2 ((g.mass i).trans_le (d.u i))
      (massNN6 _) (by positivity))
  · unfold um6
    simp_rw [pow_succ]
    exact aveLim6 d k v h (FLimit6 g v.1) (fun _ u => FBound6 d g v.1 u)

end Marked
end
end

/-! BarM -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α B U : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
  {σ τ γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (τ i)]
  [∀ i, IsFiniteMeasure (γ i)]
variable (d : Base6 μ ν G K N σ α U) (g : Conditional6 γ G)
    (l : Slow6 G K N μ α U σ τ)
variable {z : ℂ}

def ht6 (μ : Measure ℝ) (α : ℝ) (z : ℂ) := (α:ℂ)*delta6 μ z

theorem polyMod6 {u α : ℝ} {z d F : ℂ} (k : ℕ) :
    (u:ℂ)^k*mod6 α u z d F =
      ((u:ℂ)^(k+1)+α*d*(u:ℂ)^(k+2) - (u:ℂ)^k*F -
       2*(α*d)*((u:ℂ)^(k+1)*F) - (α*d)^2*((u:ℂ)^(k+2)*F))/z := by
  unfold mod6 factor6;ring

theorem umCast6 (ν : Measure H) (G : H → ℝ → ℝ) (k : ℕ) :
    (∫ i, (susc G i:ℂ)^k ∂ν) = (um6 ν G k:ℂ) := by
  simp only [um6,←integral_complex_ofReal,Complex.ofReal_pow]

include d g
theorem polyAve6 (k : ℕ) (h : 0 < z.im) :
    Integrable (fun i => (susc G i:ℂ)^k*modified6 μ α G γ z i) ν ∧
    mbAvg6 ν μ α G γ k z =
      ((um6 ν G (k+1):ℂ)+ht6 μ α z*um6 ν G (k+2)-fbAvg6 ν G γ k z -
       2*ht6 μ α z*fbAvg6 ν G γ (k+1) z - ht6 μ α z ^2*fbAvg6 ν G γ (k+2) z)/z := by
  let t := ht6 μ α z
  have u := (intU6 d (k+1)).add ((intU6 d (k+2)).const_mul t)
  have v (j) := intAve6 d j (mean6 d g z h).1
  have w := u.sub (v k)
  have y := w.sub ((v (k+1)).const_mul (2*t))
  have r := y.sub ((v (k+2)).const_mul (t^2))
  unfold mbAvg6 ave6 modified6
  simp_rw [polyMod6]
  refine ⟨r.div_const _,?_⟩
  have q := integral_sub y ((v (k+2)).const_mul (t^2))
  have q' := integral_sub w ((v (k+1)).const_mul (2*t))
  have q'' := integral_sub u (v k)
  have q''' := integral_add (intU6 d (k+1)) ((intU6 d (k+2)).const_mul t)
  simp only [Pi.sub_apply,Pi.add_apply] at q q' q'' q'''
  rw [integral_div]
  change (∫ i, (susc G i:ℂ)^(k+1)+t*(susc G i:ℂ)^(k+2) - (susc G i:ℂ)^k*cond6 γ z i -
       2*t*((susc G i:ℂ)^(k+1)*cond6 γ z i) - t^2*((susc G i:ℂ)^(k+2)*cond6 γ z i) ∂ν)/z = _
  rw [q,q',q'',q''',integral_const_mul,integral_const_mul,integral_const_mul,umCast6,umCast6]
  rfl

theorem intMod6 (h : 0 < z.im) : Integrable (modified6 μ α G γ z) ν := by
  simpa using (polyAve6 d g 0 h).1

include l
theorem belowM6 (k : ℕ) :
    Below6 (mbAvg6 ν μ α G γ k) (∫ i, susc G i^k*target6 σ G N i ∂ν) := by
  refine ⟨fun x v => ?_,fun x v => aveSign6 d k (intMod6 d g v)
    (fun i => (modFormula6 d g l i _ v).1),fun x v => ?_⟩
  · have f (j) := (belowF6 d g j).diff x v
    have t : DifferentiableAt ℂ (fun y => ht6 μ α (y^2)) x :=
      (((belowS6 d).diff x v).const_sub _).const_mul _
    have n : x^2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mp (rn6 v.1))
    apply DifferentiableAt.congr_of_eventuallyEq
      ((((((t.mul_const (um6 ν G (k+2):ℂ)).const_add (um6 ν G (k+1):ℂ)).sub (f k)).sub
        ((t.const_mul 2).mul (f (k+1)))).sub ((t.pow 2).mul (f (k+2)))).div
          (differentiableAt_id.pow 2) n)
    have r := (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds v.1)).and
      (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds v.2))
    filter_upwards [r] with y o
    exact (polyAve6 d g k (sqUp6 o)).2
  obtain ⟨_,_,b⟩ := MBound6 d g l v
  exact aveLim6 d k v (fun _ h => intMod6 d g h) (MLimit6 d g l v) b

end Marked
end
end

#print Marked.Below6
#check Marked.uBound6
#print axioms Marked.uBound6
#check Marked.intU6
#print axioms Marked.intU6
#check Marked.intAve6
#print axioms Marked.intAve6
#check Marked.aveSign6
#print axioms Marked.aveSign6
#check Marked.aveLim6
#print axioms Marked.aveLim6
#check Marked.csSlope6
#print axioms Marked.csSlope6
#check Marked.nearQ6
#print axioms Marked.nearQ6
#check Marked.belowS6
#print axioms Marked.belowS6
#check Marked.belowF6
#print axioms Marked.belowF6
#check Marked.polyMod6
#print axioms Marked.polyMod6
#check Marked.umCast6
#print axioms Marked.umCast6
#check Marked.polyAve6
#print axioms Marked.polyAve6
#check Marked.intMod6
#print axioms Marked.intMod6
#check Marked.belowM6
#print axioms Marked.belowM6
