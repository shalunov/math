module
public import SKEndpointMarks

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
open Matrix
variable {Γ β : ℝ} (x y : Cube n)
variable {S T : Finset ℝ} {F G : (ℝ → Cube n) → ℝ}

def pairValue (β : ℝ) (F G : (ℝ → Cube n) → ℝ) (p : History n) :=
  F (spinPath p) * G (fun t => spinPath p (β-t))

def endpointMoment (β : ℝ) (ν : Measure (History n)) (F G : (ℝ → Cube n) → ℝ) :=
  ∫ p in pinned x y β, pairValue β F G p ∂ν

def transferEntry (d : Cube n → ℝ) (Γ β : ℝ) (S : Finset ℝ) (F : (ℝ → Cube n) → ℝ) :=
  ∑ g : ↥S → Cube n, markedM d Γ (β/2) 0 (testPlan S F g) x y

theorem pin_expand (hf : DependsAt S F) (hg : DependsAt T G) (β : ℝ) (p : History n) :
    (pinned x y β).indicator (fun p => (pairValue β F G p : ℂ)) p =
      ∑ g : ↥S → Cube n, ∑ k : ↥T → Cube n,
        observe (spinPath p) (pinPlan x y β (testPlan S F g) ++ mirror β (testPlan T G k)) := by
  by_cases h : p ∈ pinned x y β
  · simp only [observe_append,observe_mirror,pin_observe,Set.indicator_of_mem h,
      ← Finset.mul_sum,← star_sum,test_eval hf,test_eval hg,← Finset.sum_mul,pairValue,Complex.ofReal_mul]
    rw [Complex.star_def,Complex.conj_ofReal]
  simp only [observe_append,pin_observe,Set.indicator_of_notMem h,zero_mul,Finset.sum_const_zero]

theorem pin_integrable (hf : DependsAt S F) (hg : DependsAt T G) (β : ℝ)
    (ν : Measure (History n)) [IsFiniteMeasure ν] :
    IntegrableOn (pairValue β F G) (pinned x y β) ν := by
  have e : Integrable ((pinned x y β).indicator (fun p => (pairValue β F G p : ℂ))) ν := by
    have p := funext (pin_expand x y hf hg β)
    rw [p]
    exact integrable_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => obs_int _ _)
  exact ((integrable_indicator_iff (pinned_meas x y β)).mp e).re

theorem endpoint_entry (d : Cube n → ℝ) (hg : 0 ≤ Γ) (hb : 0 < β)
    (hs : ∀ t ∈ S, t ∈ Icc 0 (β/2)) (ht : ∀ t ∈ T, t ∈ Icc 0 (β/2))
    (hf : DependsAt S F) (hk : DependsAt T G) :
    (endpointMoment x y β (gibbsLoops d Γ β) F G : ℂ) =
      transferEntry x y d Γ β S F * star (transferEntry x y d Γ β T G) / partition (basis d Γ) β := by
  have := gibbs_probability d hg hb.le
  rw [endpointMoment,← integral_complex_ofReal,← integral_indicator (pinned_meas x y β),
    funext (pin_expand x y hf hk β)]
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => obs_int _ _)]
  simp_rw [integral_finsetSum _ (fun _ _ => obs_int _ _)]
  simp only [transferEntry,star_sum,Finset.sum_mul,Finset.mul_sum,Finset.sum_div,
    pinned_mark x y d hg hb (test_order hb hs F _) (test_order hb ht G _)]
  exact Finset.sum_comm

-- REPORTS
end SK
end
end
#check SK.pin_expand
#print axioms SK.pin_expand
#check SK.pin_integrable
#print axioms SK.pin_integrable
#check SK.endpoint_entry
#print axioms SK.endpoint_entry
