module
public import SKRRestoredPath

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

def readMany (k : ℕ) (f : P → T) (x : Fin k → P) := fun i => f (x i)

theorem many_map (μ : Measure P) [IsProbabilityMeasure μ] {f : P → T}
    (k : ℕ) (a : Measurable f) :
    (iidPaths μ k).map (readMany k f) = iidPaths (μ.map f) k :=
  Measure.pi_map_pi (μ:=fun _ : Fin k => μ) (f:=fun _ => f) (fun _ => a.aemeasurable)

theorem read_many_meas {f : P → T} (k : ℕ) (a : Measurable f) : Measurable (readMany k f) :=
  measurable_pi_lambda _ fun _ => a.comp (measurable_pi_apply _)

theorem restored_joint_paths (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (g : Sample (n+1)) (k : ℕ) :
    (iidPaths (gibbsLoops (energy g) Γ β) k).map (readMany k (rail β)) =
    (reweight (iidPaths (unweightedPair Γ β (bathBonds g)) k)
        (many (rowAction β (freshRow g)))).map (readMany k (stitch β)) := by
  have := gibbs_probability (energy g) hg hb.le
  have := pair_after_prob hg hb (bathBonds g) (freshRow g)
  have := pair_before_prob hg hb (bathBonds g)
  rw [many_map _ _ (rail_m _),restore_path_law hg hb hn g,
    ← many_map _ k (stitch_m β),restoredPair,iid_tilt (row_action_tame ..)]

def jointSuccessor (Γ β : ℝ) (J : Sample n) (g : Fin n → ℝ)
    (F : (Fin m → Rail (n+1)) → ℝ) :=
  (∫ z, Real.exp (many (rowAction β g) z) * F (readMany m (stitch β) z)
      ∂iidPaths (unweightedPair Γ β J) m) /
    (∫ p, restoreMass Γ β g p ∂deletedGibbs Γ β J)^m

theorem replica_successor (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (g : Sample (n+1)) {F : (Fin m → Rail (n+1)) → ℝ} (f : Measurable F) :
    (∫ p, F (readMany m (rail β) p) ∂iidPaths (gibbsLoops (energy g) Γ β) m) =
    jointSuccessor Γ β (bathBonds g) (freshRow g) F := by
  have := pair_before_prob hg hb (bathBonds g)
  rw [← integral_map (read_many_meas _ (rail_m _)).aemeasurable f.aestronglyMeasurable,
    restored_joint_paths hg hb hn,integral_map (read_many_meas _ (stitch_m _)).aemeasurable
      f.aestronglyMeasurable,reweight_int (many_tame _ (row_action_tame ..)),
    many_mass,pair_normalize hg hb]
  rfl

-- REPORTS
end SK
end
end
#check SK.many_map
#print axioms SK.many_map
#check SK.read_many_meas
#print axioms SK.read_many_meas
#check SK.restored_joint_paths
#print axioms SK.restored_joint_paths
#check SK.replica_successor
#print axioms SK.replica_successor
