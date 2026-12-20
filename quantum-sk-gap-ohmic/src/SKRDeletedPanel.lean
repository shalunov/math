module
public import SKRDeletionComparison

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

def deletedTest (Γ β : ℝ) (n : ℕ) (w : Fin m → Fin d) (F : MarkedPanel d → ℝ) :=
  ∫ J, bareReading Γ β J (F ∘ decodeMarked (lastSpin n) w) ∂disorder n

theorem panel_comparison (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (r : Fin d ↪ ℕ) (w : Fin m → Fin d) {F : MarkedPanel d → ℝ}
    (u : Measurable F) (v : ∀ p, |F p| ≤ 1) (b : ∀ p, 0 ≤ F p) :
    (∫ x, F (markedRead r w x) ∂(cloneRetainedLaw hg hb 0 0 (lastSpin n)).toMeasure) ∈
      Set.Icc (Real.exp (-rowBudget d β) * deletedTest Γ β n w F)
        (Real.exp (rowBudget d β) * deletedTest Γ β n w F) := by
  have e := annealed_comparison hg hb hn (F:=F ∘ decodeMarked (lastSpin n) w)
    (u.comp (decode_marked_meas _ w)) (fun _ => v _) (fun _ => b _)
  rw [read_marked_finite hg hb _ r w (F:=F) ⟨u,1,v⟩]
  simp only [clone_marked_zero_exact hg hb]
  simp only [Function.comp_apply,decode_original hb] at e
  exact e

def deletedEvent (Γ β : ℝ) (n : ℕ) (w : Fin m → Fin d) (U : Set (MarkedPanel d)) :=
  deletedTest Γ β n w (U.indicator (fun _ => 1))

theorem event_comparison (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (r : Fin d ↪ ℕ) (w : Fin m → Fin d) {U : Set (MarkedPanel d)} (o : MeasurableSet U) :
    (cloneRetainedLaw hg hb 0 0 (lastSpin n)).toMeasure.real (markedRead r w ⁻¹' U) ∈
      Set.Icc (Real.exp (-rowBudget d β) * deletedEvent Γ β n w U)
        (Real.exp (rowBudget d β) * deletedEvent Γ β n w U) := by
  have e := panel_comparison hg hb hn r w (F:=U.indicator (fun _ => 1))
    (measurable_const.indicator o) (by intro p; simp only [indicator]; split <;> norm_num)
    (by intro p; simp only [indicator]; split <;> norm_num)
  rw [← integral_indicator_one ((marked_continuous r w).measurable o)]
  exact e

-- REPORTS
end SK
end
end
#check SK.panel_comparison
#print axioms SK.panel_comparison
#check SK.event_comparison
#print axioms SK.event_comparison
