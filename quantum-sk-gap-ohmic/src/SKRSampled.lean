module
public import SKRAdaptive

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

def sampledPhysical (Γ : ℝ) (hb : 0 < β) (ρ : ProbabilityMeasure CloneRetained) (x : CloneRetained) :=
  retainedGood Γ hb ρ x ∧ onFiber ρ x ∧
  (∀ j, dualRegular hb x j ∧ markedNeighbors hb x j) ∧
    ∀ j n d m (l : Fin m → Fin d) b, hitAverage hb ρ j l b n x = restoredMean ρ x (hitKey hb j n l x.1)

theorem sampled_physical (h : retainedAlong hg hb N i ρ) :
    ∀ᵐ x ∂ρ.toMeasure, sampledPhysical Γ hb ρ x := by
  have k := ae_all_iff.mpr fun j => ae_all_iff.mpr fun n => ae_all_iff.mpr fun d =>
    ae_all_iff.mpr fun m => ae_all_iff.mpr fun l : Fin m → Fin d => adaptive_identity h j n l
  filter_upwards [retained_good h,on_fiber h,dual_regular h,marked_neighbors h,k] with x g f a b c
  exact ⟨g,f,fun j => ⟨a j,b j⟩,c⟩

theorem sampled_hit_limit (h : retainedAlong hg hb N i ρ) (a : sampledPhysical Γ hb ρ x)
    (j : ℕ) (l : Fin m → Fin d) {w : ℝ}
    (z : ∀ u ∈ empiricalFiber ρ l (physicalSplit hb x j d), u.val = w) (b : Bool) :
    Tendsto (fun n => hitAverage hb ρ j l b n x) atTop (𝓝 w) := by
  simp_rw [a.2.2.2]
  exact restored_limit h a.2.1 _ (hits_converge a.1 (a.2.2.1 j).1 (a.2.2.1 j).2 d) l z

theorem sampled_pair_limit (h : retainedAlong hg hb N i ρ) (a : sampledPhysical Γ hb ρ x)
    (j : ℕ) (l : Fin 2 → Fin d) (r : l 0 ≠ l 1) (b : Bool) :
    Tendsto (fun n => hitAverage hb ρ j l b n x) atTop (𝓝 (cloneActualDualRadius hb x j)) :=
  sampled_hit_limit h a j l (fun _ p => split_pair_exact h r p) b

theorem pair_exact_at_labels (h : retainedAlong hg hb N i ρ) (a : sampledPhysical Γ hb ρ x)
    (r : Fin d ↪ ℕ) (l : Fin 2 → Fin d) :
    restoredMean ρ x (cloneGlobalMomentKey r l) = cloneRetainedScalar hb x (r (l 0)) (r (l 1)) := by
  obtain ⟨u,v,t,z,k⟩ := fiber_bracket h a.2.1 r l
  exact le_antisymm (k.2.trans_eq (pair_fiber h z)) ((pair_fiber h t).symm.trans_le k.1)

theorem physical_window (h : retainedAlong hg hb N i ρ) (a : sampledPhysical Γ hb ρ x)
    (j : ℕ) (l : Fin m → Fin d) :
    ∃ z ∈ empiricalFiber ρ l (physicalSplit hb x j d), ∀ U : Set (PinPanel d × ↥Band),
    IsOpen U → (physicalSplit hb x j d,z) ∈ U →
      0 < liminf (fun k => panelMass Γ β l (Fin.pos (i k)) U) atTop := by
  obtain ⟨z,e⟩ := split_fiber_nonempty h a.1 (a.2.2.1 j).1 (a.2.2.1 j).2 l
  exact ⟨z,e,fun _ o v => fiber_persists h e o v⟩

-- REPORTS
end SK
end
end
#check SK.sampled_physical
#print axioms SK.sampled_physical
#check SK.sampled_hit_limit
#print axioms SK.sampled_hit_limit
#check SK.sampled_pair_limit
#print axioms SK.sampled_pair_limit
#check SK.pair_exact_at_labels
#print axioms SK.pair_exact_at_labels
#check SK.physical_window
#print axioms SK.physical_window
