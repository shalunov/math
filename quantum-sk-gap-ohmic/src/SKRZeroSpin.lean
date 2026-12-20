module
public import SKRSameLaw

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

theorem free_centered (hg : 0 ≤ Γ) (hb : 0 < β) :
    (∫ p, timeMean β 0 p ∂freeLoops 1 Γ β) = 0 := by
  have := free_prob hg hb 1
  have a := (conditional_mean hg hb 0 0 0).trans (zero_field_mean hg hb 0)
  rw [conditionalSite,reweight_int (spin_bounded ..)] at a
  simpa [spinExp,expoZ] using a

theorem free_spin_zero (hg : 0 ≤ Γ) (hb : 0 < β) (ht : t ∈ Set.Icc 0 β) :
    (∫ p, spin p 0 t ∂freeLoops 1 Γ β) = 0 := by
  have := free_prob hg hb 1
  have h (v : ℝ) (e : v ∈ Set.Icc 0 β) :
      (∫ p, spin p 0 0 ∂freeLoops 1 Γ β) = ∫ p, spin p 0 v ∂freeLoops 1 Γ β := by
    have k : β-v ∈ Set.Icc 0 β := ⟨sub_nonneg.mpr e.2,sub_le_self _ e.1⟩
    have b := free_word_shift hg k [0] (by simp [hb.le])
    have r : cutAt β (β-v) 0 = v := by rw [cutAt,if_pos k.1];ring
    simpa only [pinWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,r] using b
  have u := free_centered hg hb
  have z : Integrable (Function.uncurry fun p : History 1 => fun r : ℝ => spin p 0 (β*r))
      ((freeLoops 1 Γ β).prod clock) := tame_int (clock_signal β)
  rw [show timeMean (n:=1) β 0 = fun p => ∫ r, spin p 0 (β*r) ∂clock from rfl,
    integral_integral_swap z] at u
  rw [← h t ht]
  have e := integral_congr_ae (μ:=clock) (f:=fun _ => ∫ p, spin p 0 0 ∂freeLoops 1 Γ β)
    (g:=fun r => ∫ p, spin p 0 (β*r) ∂freeLoops 1 Γ β)
    (mem_unit_clock.mono fun x hx => h _ (clock_duration hb hx))
  simpa using e.trans u

theorem row_centered (hg : 0 ≤ Γ) (hb : 0 < β) (p : History n) (i : Fin n) :
    (∫ z, rowLoad β i (p,z) ∂freeLoops 1 Γ β) = 0 := by
  have := free_prob hg hb 1
  have a : Integrable (Function.uncurry fun z : History 1 => rowPoint β i (p,z))
      ((freeLoops 1 Γ β).prod clock) :=
    tame_int (pair_tame (r:=fun t : History 1 × ℝ => ((p,t.1),t.2)) (row_joint β i) (by fun_prop))
  simp only [rowLoad]
  rw [integral_const_mul,integral_integral_swap a]
  suffices (∫ t, ∫ z, rowPoint β i (p,z) t ∂freeLoops 1 Γ β ∂clock) = 0 by rw [this,mul_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [mem_unit_clock] with t e
  simp only [rowPoint,integral_const_mul,free_spin_zero hg hb (clock_duration hb e),mul_zero,
    Pi.zero_apply]

-- REPORTS
end SK
end
end
#check SK.free_centered
#print axioms SK.free_centered
#check SK.free_spin_zero
#print axioms SK.free_spin_zero
#check SK.row_centered
#print axioms SK.row_centered
