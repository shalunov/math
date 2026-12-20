module
public import SKJointSampling

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {T : (Fin m → History n) → ℝ}

def annealedPairing (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ)
    (p : ℕ) (e : Fin m) (T : (Fin m → History n) → ℝ) :=
  ∫ J, ∫ z, cavityPairing β p e T (commonBath Γ β γ X a J z) ∂powerLaw n ∂disorder n

def sampleTest (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (T : (Fin m → History n) → ℝ) (z : Combined n) :=
  ∫ x, T x ∂iidPaths (livePaths Γ β γ X a z) m

def sampleScore (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (k : ℕ)
    (e : Fin m) (T : (Fin m → History n) → ℝ) (z : Combined n) :=
  cavityScore β k e T (z.2 k) (livePaths Γ β γ X a z)

theorem sample_test_int (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (w : Tame T) :
    Integrable (sampleTest Γ β γ X a T) (combinedLaw n) := by
  obtain ⟨C,c⟩ := w.2
  exact sample_integrable hg hb hn ha γ X (T:=fun _ => T) (w.1.comp measurable_snd)
    (integrable_const C) (fun _ => ⟨w,c⟩)

theorem sample_parts (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern)
    (k : ℕ) (e : Fin m) (w : Tame T) :
    Integrable (sampleScore Γ β γ X a k e T) (combinedLaw n) ∧
    Integrable (fun J => ∫ z, cavityPairing β (k+1) e T (commonBath Γ β γ X a J z) ∂powerLaw n)
      (disorder n) ∧
    (∫ z, sampleScore Γ β γ X a k e T z ∂combinedLaw n) =
      powerScale n k γ * a k * annealedPairing Γ β γ X a (k+1) e T := by
  obtain ⟨C,c⟩ := w.2
  have y : Integrable (fun z : PowerDraw n => C * (((↑(k+1):ℝ)+2+tensorBill (z k))*Real.sqrt n))
      (powerLaw n) :=
    (((integrable_const _).add ((power_eval n k).integrable_comp_of_integrable
      (bill_int hn (k+1)))).mul_const _).const_mul _
  have i : Integrable (sampleScore Γ β γ X a k e T) ((disorder n).prod (powerLaw n)) := by
    refine sample_integrable (T:=fun z x => T x * actualSource β k z (x e))
      hg hb hn ha γ X ?_ (y.comp_snd (disorder n)) ?_
    · change Measurable (fun u : Combined n × (Fin m → History n) =>
        T u.2 * tensorSource β (u.1.2 k) (u.2 e))
      apply (w.1.comp measurable_snd).mul
      unfold tensorSource tensorForm multiCoeff
      refine Finset.measurable_fun_sum _ fun i _ => Measurable.mul ?_ (by fun_prop)
      exact Finset.measurable_fun_prod _ fun j _ =>
        ((mean_tame β (i j)).1.comp ((measurable_pi_apply e).comp measurable_snd)).div_const _
    intro z
    refine ⟨tame_mul w (pair_tame (source_tame β (z.2 k)) (measurable_pi_apply e)),?_⟩
    intro x
    rw [abs_mul]
    exact mul_le_mul (c x) (source_cap (z.2 k) β (paid_corner hn _) _) (abs_nonneg _)
      ((abs_nonneg _).trans (c x))
  have l (J : Sample n) : (∫ z, sampleScore Γ β γ X a k e T (J,z) ∂powerLaw n) =
      powerScale n k γ * a k * ∫ z, cavityPairing β (k+1) e T
        (commonBath Γ β γ X a J z) ∂powerLaw n :=
    full_replica_parts hg hb hn ha γ X J k e w
  refine ⟨i,?_,?_⟩
  · have d : 0 < a k := lt_of_lt_of_le zero_lt_one (ha k).1
    have r : 0 < powerScale n k γ := by unfold powerScale;positivity
    apply (i.integral_prod_left.div_const (powerScale n k γ * a k)).congr
    filter_upwards with J
    rw [l,mul_div_cancel_left₀ _ (by positivity)]
  rw [combinedLaw,integral_prod _ i]
  simp_rw [l]
  rw [integral_const_mul,annealedPairing]

-- REPORTS
end SK
end
end
#check SK.sample_test_int
#print axioms SK.sample_test_int
#check SK.sample_parts
#print axioms SK.sample_parts
