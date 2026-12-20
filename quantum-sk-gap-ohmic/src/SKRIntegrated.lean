module
public import SKRSharedRow
public import SKRBathKernel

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

variable {F : (Fin m → Rail (n+1)) → ℝ}

theorem trial_tame [NeZero l] (hg : 0 ≤ Γ) (hb : 0 < β)
    (u : Measurable F) (v : ∀ p, |F p| ≤ 1) :
    Tame (fun J => trialReading Γ β J F l) := by
  have k : Tame (fun z : (Fin n → ℝ) × BathDraw n m l => physicalBatch β z.1 F z.2) :=
    ⟨batch_meas β l u,1,fun z => batch_cap β z.1 u v z.2⟩
  obtain ⟨a,C,b⟩ := tame_avg (tame_swap k) (white (Fin n))
  refine ⟨a.stronglyMeasurable.integral_kernel (κ:=sampledBathKernel hg hb n m l)
    |>.measurable,C,?_⟩
  intro J
  have := pair_before_prob hg hb J
  have h : Tame (fun z : BathDraw n m l => ∫ g, physicalBatch β g F z ∂white (Fin n)) :=
    ⟨a,C,b⟩
  exact (abs_integral_le_integral_abs ..).trans
    ((integral_mono (tame_int h).abs (integrable_const C) b).trans_eq (by simp))

def sampledReading (Γ β : ℝ) (n : ℕ) (l : Fin m → Fin d) (F : MarkedPanel d →ᵇ ℝ) (c : ℕ) :=
  ∫ J, trialReading Γ β J (F ∘ decodeMarked (lastSpin n) l) c ∂disorder n

theorem annealed_batch_error [NeZero l] (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (u : Measurable F) (v : ∀ p, |F p| ≤ 1) :
    ((∫ J, trialReading Γ β J F l ∂disorder n) -
      (∫ x, jointSuccessor Γ β x.1 x.2 F ∂(disorder n).prod (white (Fin n))))^2 ≤
      4 * Real.exp (2*(m:ℝ)^2*β^2) / l := by
  have a := joint_successor_tame hg hb hn u v
  have i : Tame (fun J => exactReading Γ β J F) := tame_avg a (white (Fin n))
  have j := trial_tame (l:=l) hg hb u v
  have t := tame_sub j i
  have e := sq_integral_le t (disorder n)
  rw [integral_prod _ (tame_int a)]
  rw [integral_sub (tame_int j) (tame_int i)] at e
  refine e.trans ?_
  exact (integral_mono (μ:=disorder n) (tame_int (tame_sq t))
    (integrable_const _) (fun J => batch_error hg hb hn u v J)).trans_eq (by simp)

theorem marked_batch_error [NeZero l] (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (r : Fin m → Fin d) (F : MarkedPanel d →ᵇ ℝ) (v : ∀ p, |F p| ≤ 1) :
    (sampledReading Γ β n r F l - successorReading Γ β n r F)^2 ≤
      4 * Real.exp (2*(d:ℝ)^2*β^2) / l :=
  annealed_batch_error hg hb hn (F.continuous.measurable.comp (decode_marked_meas (lastSpin n) r))
    (fun _ => v _)

-- REPORTS
end SK
end
end
#check SK.trial_tame
#print axioms SK.trial_tame
#check SK.annealed_batch_error
#print axioms SK.annealed_batch_error
#check SK.marked_batch_error
#print axioms SK.marked_batch_error
