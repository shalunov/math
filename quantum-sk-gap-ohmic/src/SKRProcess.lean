module
public import SKRCylinders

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

def wordShift (μ : Measure SingleLoop) (β a : ℝ) :=
  ∀ l : List ℝ, (∀ t ∈ l, t ∈ Set.Icc 0 β) →
    (∫ p, pinWord l p ∂μ) = ∫ p, pinWord (l.map (cutAt β a)) p ∂μ

theorem cylinder_shift (h : wordShift μ₀ β t) (u : ι → ℝ) (hu : ∀ i, u i ∈ Set.Icc 0 β)
    (z : ι → Bool) (S : Finset ι) (l : List ℝ) (w : ∀ v ∈ l, v ∈ Set.Icc 0 β) :
    (∫ p in matchesPins u z S, pinWord l p ∂μ₀) =
    ∫ p in matchesPins (cutAt β t ∘ u) z S, pinWord (l.map (cutAt β t)) p ∂μ₀ := by
  induction S using Finset.induction_on generalizing l with
  | empty => simpa [matchesPins] using h l w
  | @insert i S _ ih =>
    have c : ∀ v ∈ u i :: l, v ∈ Set.Icc 0 β := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|k
      · exact hu i
      exact w _ k
    rw [pin_insert,pin_insert,ih l w,ih _ c,List.map_cons,Function.comp_apply]

theorem finite_shift [Fintype ι] (h : wordShift μ₀ β t) (u : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc 0 β) :
    μ₀.map (recordPins u) = μ₀.map (recordPins (cutAt β t ∘ u)) := by
  apply Measure.ext_of_singleton
  intro z
  have q := cylinder_shift h u hu z Finset.univ [] (by simp)
  have k (v : ι → ℝ) : recordPins v ⁻¹' {z} = matchesPins v z Finset.univ := by
    ext p
    change recordPins v p = z ↔ _
    simp [matchesPins,funext_iff,recordPins]
  rw [Measure.map_apply (record_meas _) (measurableSet_singleton _),
    Measure.map_apply (record_meas _) (measurableSet_singleton _),k,k]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simpa [pinWord,measureReal_def] using q

theorem process_shift (h : wordShift μ₀ β t) (u : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc 0 β) :
    μ₀.map (recordPins u) = μ₀.map (recordPins (cutAt β t ∘ u)) := by
  let L := μ₀.map (recordPins u)
  let P := fun J : Finset ι => L.map J.restrict
  have p : IsProjectiveLimit L P := fun _ => rfl
  apply p.unique
  intro J
  unfold P L
  rw [Measure.map_map (Finset.measurable_restrict _) (record_meas _),
    Measure.map_map (Finset.measurable_restrict _) (record_meas _)]
  exact (finite_shift h (fun j : J => u j) (fun j => hu j)).symm

theorem conditional_process (hg : 0 ≤ Γ) (g : GridGood Γ hb w)
    (v : unitProfile Γ hb w =ᵐ[clock2] D) (q y : ℝ) (ht : t ∈ Set.Icc 0 β) :
    let X := shiftedMark (β^2/4) 0 D
    let μ := cloneOriginalTerminalKernel hg hb X q y
    let τ : Set.Icc (0:ℝ) β → ℝ := Subtype.val
    μ.map (recordPins τ) = μ.map (recordPins (cutAt β t ∘ τ)) := by
  intro X μ τ
  unfold μ
  rw [native_site_identification]
  have := conditional_prob hg hb X q y
  exact process_shift (conditional_word hg g v ht q y) τ (fun i => i.property)

-- REPORTS
end SK
end
end
#check SK.cylinder_shift
#print axioms SK.cylinder_shift
#check SK.finite_shift
#print axioms SK.finite_shift
#check SK.process_shift
#print axioms SK.process_shift
#check SK.conditional_process
#print axioms SK.conditional_process
