module
public import SKTreeLoad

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

def zTree (hb : 0 < β) (D : Kern) (z : ↥Band) (x : ReplicaTape) (k : ℕ) (y : Fin m → History 1) :=
  treeLoad x k (meshIndex k z) (fun j => β^2*level k j)
    (fun i => timeMean β 0 (y i))
    (fun i => β^2*inner ℝ (D - (rounded k z).val • probeMark hb 0) (Qblock β (y i)))

def yTree (β : ℝ) (D : Kern) (z : ↥Band) (x : ReplicaTape) (k m : ℕ) :=
  treeLoad x k (meshIndex k z) (fun j => β^2/2*(level k j)^2) (fun _ : Fin m => 1)
    (fun _ => β^2/2*(‖D‖^2-(rounded k z).val^2))

theorem z_tree_cov (hg : 0 ≤ Γ) (hb : 0 < β)
    (t : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ) (y : Fin m → History 1) (i j : Fin m) :
    zPanel hb D (coarse k (edgeOf m (firstPanel m x))) y (i,j) = rowDot (zTree hb D z x k y) i j := by
  rw [zTree,tree_cov hg hb t hx _ (by simp [level])
    (fun _ _ h => mul_le_mul_of_nonneg_left (level_mono k h) (sq_nonneg _))
    _ _ (fun p => remainder_variance hb (rounded_top_clock a k) (y p)) _ _
    (shared_cap t hx a k i j),zPanel,scalarBlock,shared]
  by_cases e : i = j
  · subst j
    simp only [if_true,inner_sub_left,real_inner_smul_left,Qblock,static_unit hb]
    change _ = β^2*(rounded k z).val * _ * _ + _
    ring
  simp only [if_neg e,coarse_entry t hx k e,real_inner_smul_left,static_unit hb,add_zero]
  rw [rounded]
  ring

theorem y_tree_cov (hg : 0 ≤ Γ) (hb : 0 < β)
    (t : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ) (i j : Fin m) :
    yPanel hb D (coarse k (edgeOf m (firstPanel m x))) (i,j) = rowDot (yTree β D z x k m) i j := by
  have f : 0 ≤ (rounded k z).val := by change 0 ≤ level _ _;unfold level;positivity
  have r := (mesh_error k (a.2.1 z a.1).1).1.trans (top_le_norm a)
  have b : Monotone (fun j => β^2/2 * level k j ^ 2) :=
    fun i j h => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold level;positivity)
      (level_mono k h) _) (by positivity)
  rw [yTree,tree_cov hg hb t hx _ (by simp [level]) b _ _
    (fun _ => mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ f r 2))) _ _
    (shared_cap t hx a k i j),yPanel,scalarBlock,shared]
  by_cases e : i = j
  · simp only [if_pos e,mul_one]
    change _ = β^2/2*(rounded k z).val^2 + _
    ring
  simp only [if_neg e,coarse_entry t hx k e,norm_smul,mul_pow,static_length hb,Real.norm_eq_abs,
    sq_abs,mul_one,add_zero]
  rfl

theorem tree_realization (hg : 0 ≤ Γ) (hb : 0 < β)
    (t : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ) (w : WickExtension m W)
    (y : Fin m → History 1) :
    let u := coarse k (edgeOf m (firstPanel m x))
    W (zPanel hb D u y) = wickValue (flat m) (fun _ => 0) (zTree hb D z x k y) ∧
    W (yPanel hb D u) = wickValue (flat m) (fun _ => 0) (yTree β D z x k m) :=
  ⟨w.2 _ _ ⟨_,_,_,z_tree_cov hg hb t hx a k y,rfl⟩,w.2 _ _ ⟨_,_,_,y_tree_cov hg hb t hx a k,rfl⟩⟩

-- REPORTS
end SK
end
end
#check SK.z_tree_cov
#print axioms SK.z_tree_cov
#check SK.y_tree_cov
#print axioms SK.y_tree_cov
#check SK.tree_realization
#print axioms SK.tree_realization
