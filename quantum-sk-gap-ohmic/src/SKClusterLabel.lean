module
public import SKTopClock

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}
variable {α : Measure ↥Band} {z : ↥Band} {r : ↥Band}

variable {a₁ a₂ a₃ : Fin m} {hb : 0 < β}

def cluster (x : ReplicaTape) (k j : ℕ) (i : Fin m) :=
  Finset.univ.filter (fun t : Fin m => i = t ∨ j < meshIndex k (x (i,t)))

theorem cluster_mem (x : ReplicaTape) (k j : ℕ) (i t : Fin m) :
    t ∈ cluster x k j i ↔ i = t ∨ level k (j+1) ≤ pairRead x i t := by
  simp [cluster,mesh_slice,pairRead]

theorem cluster_trans (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (p : a₂ ∈ cluster x k j a₁) (r : a₃ ∈ cluster x k j a₂) :
    a₃ ∈ cluster x k j a₁ := by
  by_cases a : a₁ = a₂
  · exact a.symm ▸ r
  by_cases b : a₂ = a₃
  · exact b ▸ p
  by_cases c : a₁ = a₃
  · exact (cluster_mem ..).mpr (Or.inl c)
  rw [cluster_mem] at p r ⊢
  rw [support_symmetry s hx a₂ a₃] at r
  exact Or.inr ((le_min (p.resolve_left a) (r.resolve_left b)).trans
    (selected_ultrametric hg hb s hx (Fin.val_ne_of_ne c) (Fin.val_ne_of_ne (Ne.symm b)) (Fin.val_ne_of_ne a)))

theorem cluster_eq (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (k j : ℕ) (i t : Fin m) :
    cluster x k j i = cluster x k j t ↔ i = t ∨ j < meshIndex k (x (i,t)) := by
  rw [mesh_slice]
  change _ ↔ i = t ∨ level k (j+1) ≤ pairRead x i t
  rw [← cluster_mem]
  constructor
  · intro h
    rw [h,cluster_mem]; exact Or.inl rfl
  intro a
  have b : i ∈ cluster x k j t := by
    rw [cluster_mem,eq_comm,support_symmetry s hx]
    exact (cluster_mem ..).mp a
  ext y
  exact ⟨cluster_trans hg hb s hx b,cluster_trans hg hb s hx a⟩

def shared (x : ReplicaTape) (k l : ℕ) (i t : Fin m) :=
  if i = t then l else meshIndex k (x (i,t))

theorem shared_cap (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ) (i t : Fin m) :
    shared x k (meshIndex k z) i t ≤ meshIndex k z := by
  unfold shared
  split_ifs with h
  · exact le_rfl
  have j := every_pair_support s hx (Fin.val_ne_of_ne h)
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (a.2.1 _ j).2 (by positivity : 0 ≤ (k:ℝ)+1))

theorem coarse_entry (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (k : ℕ) {i t : Fin m} (h : i ≠ t) :
    symEdge (coarse k (edgeOf m (firstPanel m x))) (i,t) = (rounded k (x (i,t))).val := by
  simp only [symEdge]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with p|p
  · rw [dif_pos p];rfl
  rw [dif_neg p.not_gt,dif_pos p]
  change (rounded k (x (t,i))).val = _
  rw [show x (t.val,i.val) = x (i.val,t.val) from
    Subtype.ext (support_symmetry s hx _ _)]

-- REPORTS
end SK
end
end
#check SK.cluster_mem
#print axioms SK.cluster_mem
#check SK.cluster_trans
#print axioms SK.cluster_trans
#check SK.cluster_eq
#print axioms SK.cluster_eq
#check SK.shared_cap
#print axioms SK.shared_cap
#check SK.coarse_entry
#print axioms SK.coarse_entry
