module
public import SKRUndoTilt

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

variable {z : Fin m → Duo n 1}

def bareReading (Γ β : ℝ) (J : Sample n) (F : (Fin m → Rail (n+1)) → ℝ) :=
  ∫ z, F (readMany m (stitch β) z) ∂bathSample Γ β J m

theorem bare_tame (hg : 0 ≤ Γ) (hb : 0 < β) (u : Measurable F) (v : ∀ p, |F p| ≤ 1) :
    Tame (fun J => bareReading Γ β J F) := by
  have h := pair_before_prob hg hb (n:=n)
  let κ : Kernel (Sample n) (Fin m → Duo n 1) :=
    ⟨fun J => bathSample Γ β J m,sequence_meas (pair_meas hg hb n) h m⟩
  have k := pair_tame (r:=readMany m (stitch β)) (show Tame F from ⟨u,1,v⟩)
    (read_many_meas _ (stitch_m β))
  refine ⟨(k.1.stronglyMeasurable.integral_kernel (κ:=κ)).measurable,1,fun J => ?_⟩
  exact (abs_integral_le_integral_abs ..).trans ((integral_mono (tame_int k).abs
    (integrable_const 1) (fun _ => v _)).trans_eq (by simp))

theorem compare_deleted (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (u : Measurable F) (v : ∀ p, |F p| ≤ 1) (b : ∀ p, 0 ≤ F p) (J : Sample n) :
    exactReading Γ β J F ∈ Set.Icc (Real.exp (-rowBudget m β) * bareReading Γ β J F)
      (Real.exp (rowBudget m β) * bareReading Γ β J F) := by
  have := pair_before_prob hg hb J
  have k := pair_tame (r:=readMany m (stitch β)) (show Tame F from ⟨u,1,v⟩)
    (read_many_meas _ (stitch_m β))
  have e := tame_int (μ:=bathSample Γ β J m) (tame_mul (rowD_tame hg hb hn J m) k)
  rw [undo_tilt hg hb hn J u v,bareReading,← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono ((tame_int k).const_mul _) e (fun z =>
    mul_le_mul_of_nonneg_right (deleted_density hg hb hn J z).2.1 (b _)),
    integral_mono e ((tame_int k).const_mul _) (fun z =>
    mul_le_mul_of_nonneg_right (deleted_density hg hb hn J z).2.2 (b _))⟩

theorem annealed_comparison (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (u : Measurable F) (v : ∀ p, |F p| ≤ 1) (b : ∀ p, 0 ≤ F p) :
    let C := ∫ J, bareReading Γ β J F ∂disorder n
    (∫ g : Sample (n+1), ∫ p, F (readMany m (rail β) p)
      ∂iidPaths (gibbsLoops (energy g) Γ β) m ∂disorder (n+1)) ∈
        Set.Icc (Real.exp (-rowBudget m β) * C) (Real.exp (rowBudget m β) * C) := by
  have a := joint_successor_tame hg hb hn u v
  have k := tame_int (μ:=disorder n) (bare_tame hg hb u v)
  have e := tame_int (μ:=disorder n) (tame_avg a (white (Fin n)))
  dsimp only
  rw [annealed_successor hg hb hn u]
  change (∫ x, jointSuccessor Γ β x.1 x.2 F ∂(disorder n).prod (white (Fin n))) ∈ _
  rw [integral_prod _ (tame_int a),← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono (k.const_mul _) e (fun J => (compare_deleted hg hb hn u v b J).1),
    integral_mono e (k.const_mul _) (fun J => (compare_deleted hg hb hn u v b J).2)⟩

-- REPORTS
end SK
end
end
#check SK.bare_tame
#print axioms SK.bare_tame
#check SK.compare_deleted
#print axioms SK.compare_deleted
#check SK.annealed_comparison
#print axioms SK.annealed_comparison
