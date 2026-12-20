module
public import SKRDecoder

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

def successorReading (Γ β : ℝ) (n : ℕ) (l : Fin m → Fin d) (F : MarkedPanel d →ᵇ ℝ) :=
  ∫ z, jointSuccessor Γ β z.1 z.2 (F ∘ decodeMarked (lastSpin n) l)
    ∂(disorder n).prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1))

theorem finite_reading (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (F : MarkedPanel d →ᵇ ℝ) :
    successorReading Γ β n l F =
      ∫ x, F (markedRead r l x) ∂(cloneRetainedLaw hg hb 0 0 (lastSpin n)).toMeasure := by
  rw [successorReading,← annealed_successor hg hb hn
    (F.continuous.measurable.comp (decode_marked_meas _ _)),read_marked_finite hg hb _ r l (weight_tame F)]
  simp only [Function.comp_apply,decode_original hb,clone_marked_zero_exact hg hb,iidPaths]

def physicalReadings (Γ β : ℝ) (M : ℕ → ℕ) (ρ : ProbabilityMeasure CloneRetained) :=
  ∀ d m (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (F : MarkedPanel d →ᵇ ℝ),
    Tendsto (fun k => successorReading Γ β (M k) l F) atTop
      (𝓝 (∫ x, F (markedRead r l x) ∂ρ.toMeasure))

theorem successor_readings {M : ℕ → ℕ} (u : Tendsto M atTop atTop)
    (h : retainedAlong hg hb (fun n => M n + 1) (fun n => lastSpin (M n)) ρ) :
    physicalReadings Γ β M ρ := by
  intro d m r l F
  have b := marked_continuous r l
  apply (mark_test_limit h (F.continuous.comp b)
    (pair_tame (f:=(F : MarkedPanel d → ℝ)) (r:=markedRead r l) (weight_tame F) b.measurable)).congr'
  filter_upwards [u.eventually (eventually_gt_atTop 0)] with k p
  exact (finite_reading hg hb p r l F).symm

theorem last_pin_grid (h : GridLimit hg hb ν) :
    ∃ (M : ℕ → ℕ) (ρ : ProbabilityMeasure CloneRetained) (η : ProbabilityMeasure (R102RetainedGrid β)),
      Tendsto M atTop atTop ∧ pairedAlong hg hb (fun n => M n+1) (fun n => lastSpin (M n)) ρ ν 0 η := by
  obtain ⟨n,u,l⟩ := h.subsequence
  let L := fun k => n k - 1
  have z : Tendsto L atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [u.eventually (eventually_gt_atTop m)] with k b
    unfold L;omega
  have y : Tendsto (fun k => L k + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) z
  have v : Tendsto (fun k => gridLaw hg hb (L k + 1)) atTop (𝓝 ν) := by
    apply l.congr'
    filter_upwards [u.eventually (eventually_gt_atTop 0)] with k e
    simp only [L,Nat.sub_add_cancel e]
  obtain ⟨φ,ρ,p,t⟩ := clone_original_retained_extract hg hb (fun k => L k + 1)
    (fun _ => 0) (fun _ => 0) (fun k => lastSpin (L k)) (cloneMarkJumpCost Γ β 0 0) (fun _ => le_rfl)
  have a : retainedAlong hg hb (fun k => L (φ k) + 1) (fun k => lastSpin (L (φ k))) ρ :=
    ⟨y.comp p.tendsto_atTop,t⟩
  obtain ⟨ψ,η,ν',w,e,r⟩ := pair_retained a 0
  have b := p.tendsto_atTop.comp w.tendsto_atTop
  have eq : ν' = ν := tendsto_nhds_unique r (v.comp b)
  subst ν'
  exact ⟨_,_,_,z.comp b,e⟩

-- REPORTS
end SK
end
end
#check SK.finite_reading
#print axioms SK.finite_reading
#check SK.successor_readings
#print axioms SK.successor_readings
#check SK.last_pin_grid
#print axioms SK.last_pin_grid
