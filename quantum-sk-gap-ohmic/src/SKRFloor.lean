module
public import SKRZeroSpin

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {l : ℕ} {J : Sample n}

theorem restored_site_floor (hg : 0 ≤ Γ) (hb : 0 < β) (g : Fin n → ℝ) (p : History n) :
    1 ≤ restoreMass Γ β g p := by
  have := free_prob hg hb 1
  have k := tame_row (row_action_tame β g) p
  have e := exp_center_le (μ:=freeLoops 1 Γ β) (tame_int k) (tame_int (tame_exp k))
  have h : (∫ z, rowAction β g (p,z) ∂freeLoops 1 Γ β) = 0 := by
    simp only [rowAction]
    rw [integral_finsetSum _ (fun i _ => (tame_int (tame_row (row_tame β i) p)).const_mul (g i))]
    simp only [integral_const_mul,row_centered hg hb, mul_zero,Finset.sum_const_zero]
  rw [h, Real.exp_zero] at e
  exact e

abbrev bathSample (Γ β : ℝ) (J : Sample n) (m : ℕ) := iidPaths (unweightedPair Γ β J) m

def fullLoad (β : ℝ) (z : Fin m → Duo n 1) (i : Fin n) := ∑ j, rowLoad β i (z j)

theorem restore_many_floor (hg : 0 ≤ Γ) (hb : 0 < β) (J : Sample n)
    (g : Fin n → ℝ) (m : ℕ) :
    1 ≤ expoZ (bathSample Γ β J m) (many (rowAction β g)) := by
  have := (restore_positive hg hb J g).1
  have := free_prob hg hb 1
  have := pair_before_prob hg hb J
  rw [bathSample,many_mass,pair_normalize hg hb]
  apply one_le_pow₀
  have q := tame_avg (tame_exp (row_action_tame β g)) (freeLoops 1 Γ β)
  simpa only [restoreMass,rawSite,expoZ,integral_const,probReal_univ,one_smul] using
    integral_mono (integrable_const (μ:=deletedGibbs Γ β J) 1) (tame_int q) (restored_site_floor hg hb g)

theorem full_cov (hn : 0 < n) (β : ℝ) (z w : Fin m → Duo n 1) :
    ∑ i, fullLoad β z i * fullLoad β w i =
    ∑ a, ∑ b, β^2*cavityAmp n^2*inner ℝ (Rblock β (z a).1 (w b).1)
      (Rblock β (z a).2 (w b).2) := by
  simp only [fullLoad,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => row_cov hn β (z b) (w a)

theorem full_load_bound (hn : 0 < n) (β : ℝ) (z : Fin m → Duo n 1) :
    ∑ i, fullLoad β z i ^ 2 ≤ (m:ℝ)^2*β^2 := by
  simp only [sq (fullLoad β z _)]
  rw [full_cov hn]
  refine le_trans (b:=∑ _ : Fin m, ∑ _ : Fin m, β^2) ?_ (by simp;ring_nf; exact le_rfl)
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  rw [← row_cov hn]
  exact (le_abs_self _).trans (row_cap hn β (z a) (z b))

-- REPORTS
end SK
end
end
#check SK.restored_site_floor
#print axioms SK.restored_site_floor
#check SK.restore_many_floor
#print axioms SK.restore_many_floor
#check SK.full_cov
#print axioms SK.full_cov
#check SK.full_load_bound
#print axioms SK.full_load_bound
