module
public import SKFBlowup

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


def localBracket (F : ℝ → ℝ) (d s x : ℝ) : ℝ :=
  transportCell F d s (fun y => deriv F y ^ 2) x - deriv (massStep d s F) x ^ 2

theorem variance_scaling (μ : Measure P) [IsProbabilityMeasure μ] (h : Tame f)
    (u s : ℝ) (j : 0 < s) :
    (∫ y, f y ^ 2 ∂μ) - (∫ y, f y ∂μ)^2 =
      s^2*((∫ y, ((f y-u)/s)^2 ∂μ) - (∫ y, (f y-u)/s ∂μ)^2) := by
  simp_rw [div_pow,integral_div,centered_square h,integral_sub (tame_int h) (integrable_const u),
    integral_const,probReal_univ,one_smul]
  field_simp;ring

theorem local_scaling (h : controlledLog C F) (j : unitSlope F) (a : heatSmooth F)
    (p : d ∈ Set.Icc (0:ℝ) 1) (v : 0 < s) (x : ℝ) :
    localBracket F d s x = s^2*((∫ y, zoom (deriv F) s x y ^ 2 ∂heatDraw F d s x) -
      (∫ y, zoom (deriv F) s x y ∂heatDraw F d s x)^2) := by
  have := heat_draw_prob h d s x
  rw [localBracket,transportCell,(heat_draw_mean h j a p s x).deriv]
  exact variance_scaling _ (f:=fun y => deriv F (x+s*y)) ⟨by fun_prop,1,fun _ => (a _).1⟩ _ _ v

theorem variance_error {s : ℕ → ℝ} (p : ∀ n, 0 < s n) (q : Tendsto s atTop (𝓝 0))
    {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (F : ℝ → ℝ) (C : ℝ) (_ : controlledLog C F) (_ : Spatial F 0)
      (x : ℝ) (d : ℝ), d ∈ Set.Icc (0:ℝ) 1 →
      |localBracket F d (s n) x - (s n)^2 * deriv (deriv F) x ^ 2| ≤ (s n)^2 * ε := by
  by_contra b
  rw [not_eventually,frequently_atTop'] at b
  push Not at b
  choose k hk U C m a x d hd he using b
  have y : Tendsto k atTop atTop := tendsto_atTop_mono (fun n => (hk n).le) tendsto_id
  have j (n) := square_unit (heat_square (a n).smooth)
  have f (n) := spatial_square (a n) ⟨le_rfl,zero_le_one⟩
  obtain ⟨u,_,l,w,e⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).tendsto_subseq
    (x:=fun n => deriv (deriv (U n)) (x n)) (fun n => abs_le.mp (f n (x n)).1)
  have g := tilt_blowup (U:=U ∘ l) (s:=s ∘ k ∘ l) (x:=x ∘ l) (d:=d ∘ l) (fun n => p _)
    (q.comp (y.comp w.tendsto_atTop)) (fun n => f _) (fun n => j _) (fun n => (m _).1)
    (fun n => hd _) e
  have z := g 1
  have r := g 2
  have i := variance_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral aemeasurable_id] at i
  simp only [id_eq,integral_id_gaussianReal,sub_zero,NNReal.coe_one] at i
  simp only [pow_one] at z
  rw [integral_const_mul,integral_id_gaussianReal,mul_zero] at z
  simp only [mul_pow,integral_const_mul,i,mul_one] at r
  obtain ⟨n,o⟩ := (((r.sub (z.pow 2)).sub (e.pow 2)).abs.eventually
    (gt_mem_nhds (by simpa using h))).exists
  apply (he (l n)).not_ge
  rw [local_scaling (m _) (j _) (a _).smooth (hd _) (p _),← mul_sub,abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left o.le (sq_nonneg _)
-- REPORTS
end SK
end
end
#check SK.variance_scaling
#print axioms SK.variance_scaling
#check SK.local_scaling
#print axioms SK.local_scaling
#check SK.variance_error
#print axioms SK.variance_error
