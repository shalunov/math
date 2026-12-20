module
public import SKParameterSecant

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {x y d : ℝ}

theorem varied_int (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ≤ 1/2) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) (k : ℕ) (p : x ∈ Set.Icc (1:ℝ) 2) :
    Integrable (variedLog (n:=n) Γ β γ X a k x) (combinedLaw n) :=
  (ass_fluctuation hg hb hn h (vary_box ha k p) X).1

theorem averaged_secant (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ≤ 1/2) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) (k : ℕ)
    (p : x ∈ Set.Icc (1:ℝ) 2) (q : y ∈ Set.Icc (1:ℝ) 2) :
    -(4 * powerScale n k γ ^ 2 * |y-x|) ≤
      variedMean n Γ β γ X a k y - variedMean n Γ β γ X a k x := by
  let L := fun u : ℝ => variedLog (n:=n) Γ β γ X a k u
  let A := 4 * powerScale n k γ ^ 2 * |y-x|
  have i := varied_int hg hb hn h ha X k p
  have j := varied_int hg hb hn h ha X k q
  have t : Integrable (fun z => L y z-L x z) ((disorder n).prod (powerLaw n)) := j.sub i
  unfold variedMean
  erw [← integral_sub j i,integral_prod _ t]
  refine le_trans (b:=∫ _ : Sample n, -A ∂disorder n) (by simp [A])
    (integral_mono_ae (integrable_const _) t.integral_prod_left ?_)
  filter_upwards [t.prod_right_ae] with J u
  have l := (full_slope_mean hg hb hn (vary_box ha k p) γ X J k).1
  refine le_trans ?_ (integral_mono_ae (l.const_mul (y-x)) u ?_)
  · rw [integral_const_mul]
    apply (abs_le.mp ?_).1
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (full_slope_bound hg hb hn (vary_box ha k p) γ X J k) (abs_nonneg _)
  · filter_upwards [(common_average hn).1] with z r
    exact (power_shift hg hb hn ha γ X J r k x y).2

theorem varied_lipschitz (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ≤ 1/2) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) (k : ℕ)
    (p : x ∈ Set.Icc (1:ℝ) 2) (q : y ∈ Set.Icc (1:ℝ) 2) :
    |variedMean n Γ β γ X a k y - variedMean n Γ β γ X a k x| ≤
      4 * powerScale n k γ ^ 2 * |y-x| := by
  have b := averaged_secant hg hb hn h ha X k q p
  rw [abs_sub_comm x] at b
  exact abs_le.mpr ⟨averaged_secant hg hb hn h ha X k p q,by linarith⟩

theorem varied_convex_mid (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ≤ 1/2) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) (k : ℕ)
    (p : x ∈ Set.Icc (1:ℝ) 2) (u : x+d ∈ Set.Icc (1:ℝ) 2) (v : x-d ∈ Set.Icc (1:ℝ) 2) :
    let M := variedMean n Γ β γ X a k
    0 ≤ (M (x+d)-M x)+(M (x-d)-M x) := by
  have i := varied_int hg hb hn h ha X k p
  have j := varied_int hg hb hn h ha X k u
  have l := varied_int hg hb hn h ha X k v
  dsimp only [variedMean]
  rw [← integral_sub j i,← integral_sub l i]
  erw [← integral_add (j.sub i) (l.sub i)]
  apply integral_nonneg_of_ae
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=disorder n)).ae
    (common_average hn).1] with z r
  have b := (power_shift hg hb hn ha γ X z.1 r k x (x+d)).2
  have c := (power_shift hg hb hn ha γ X z.1 r k x (x-d)).2
  simp only [Pi.zero_apply,Pi.sub_apply]
  linarith

-- REPORTS
end SK
end
end
#check SK.varied_int
#print axioms SK.varied_int
#check SK.averaged_secant
#print axioms SK.averaged_secant
#check SK.varied_lipschitz
#print axioms SK.varied_lipschitz
#check SK.varied_convex_mid
#print axioms SK.varied_convex_mid
