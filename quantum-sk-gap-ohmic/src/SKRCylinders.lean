module
public import SKRTrialBridge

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

variable {ι : Type} {μ₀ : Measure SingleLoop} [IsProbabilityMeasure μ₀]

def pathBit (p : SingleLoop) (t : ℝ) : Bool := if spin p 0 t = 1 then false else true

theorem bit_is_physical (p : SingleLoop) (t : ℝ) : pathBit p t = spinPath p t 0 := by
  unfold pathBit spin SK.s
  cases spinPath p t 0 <;> norm_num

theorem bit_meas (t : ℝ) : Measurable (fun p => pathBit p t) :=
  Measurable.ite (measurableSet_eq_fun (spin_col_tame t).1 measurable_const)
    measurable_const measurable_const

def recordPins (u : ι → ℝ) (p : SingleLoop) (k : ι) := pathBit p (u k)

theorem record_meas (u : ι → ℝ) : Measurable (recordPins u) :=
  measurable_pi_lambda _ fun _ => bit_meas _

def matchesPins (u : ι → ℝ) (z : ι → Bool) (S : Finset ι) : Set SingleLoop :=
  {p | ∀ i ∈ S, pathBit p (u i) = z i}

theorem matches_meas (u : ι → ℝ) (z : ι → Bool) (S : Finset ι) :
    MeasurableSet (matchesPins u z S) := by
  have e : matchesPins u z S = ⋂ i ∈ S, {p | pathBit p (u i) = z i} := by
    ext p; simp [matchesPins]
  rw [e]
  exact S.finite_toSet.measurableSet_biInter fun i _ => (bit_meas _) (measurableSet_singleton _)

def signBit (z : Bool) : ℝ := if z then -1 else 1

theorem pin_insert (μ : Measure SingleLoop) [IsProbabilityMeasure μ] (u : ι → ℝ)
    (z : ι → Bool) (S : Finset ι) (i : ι) (l : List ℝ) :
    (∫ p in matchesPins u z (insert i S), pinWord l p ∂μ) =
      ((∫ p in matchesPins u z S, pinWord l p ∂μ) +
      signBit (z i) * (∫ p in matchesPins u z S, pinWord (u i::l) p ∂μ))/2 := by
  have f (l) := (tame_int (μ:=μ) (pin_tame l)).integrableOn (s:=matchesPins u z S)
  have k : matchesPins u z (insert i S) = matchesPins u z S ∩ {p | pathBit p (u i) = z i} := by
    ext p; simp [matchesPins,and_comm]
  rw [k,← setIntegral_indicator (show MeasurableSet {p | pathBit p (u i) = z i}
      from (bit_meas _) (measurableSet_singleton _)),
      ← integral_const_mul,← integral_add (f _) ((f _).const_mul _),← integral_div]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Set.indicator,Set.mem_ofPred_eq,bit_is_physical,pinWord,List.map_cons,List.prod_cons,
     spin,SK.s,signBit]
  cases spinPath p (u i) 0 <;> cases z i <;> simp

-- REPORTS
end SK
end
end
#check SK.bit_is_physical
#print axioms SK.bit_is_physical
#check SK.bit_meas
#print axioms SK.bit_meas
#check SK.record_meas
#print axioms SK.record_meas
#check SK.matches_meas
#print axioms SK.matches_meas
#check SK.pin_insert
#print axioms SK.pin_insert
