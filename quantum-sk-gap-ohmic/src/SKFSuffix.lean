module
public import SKFTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem tower_masses {v : ℕ → ℝ} (F : ℝ → ℝ) (r : ℕ → ℝ) (n : ℕ)
    (e : ∀ j < n, w j = v j) : heatTower w r n F = heatTower v r n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    change heatTower w r n (massStep (w n) (r n) F) =
      heatTower v r n (massStep (v n) (r n) F)
    rw [e _ (by omega)]
    exact ih _ (fun _ h => e _ (by omega))

theorem aligned_mass (α : Measure ↥Band) {i k m : ℕ} (e : k=i+m)
    (j : ℕ) (p : j < m+1) :
    slabMass α k (j+i) = slabMass (rescaledLaw (level k i) α) m j := by
  have a : level k i < 1 := by
    rw [level,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (by omega : i < k+1)
  have b := (level_mono m p).trans_eq (level_top _)
  rw [rescaled_cell,slabMass]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq,time_threshold a (show 0 < level m (j+1) by unfold level;positivity) b]
  rw [show level k (j+i+1) = level k i + (1-level k i)*level m (j+1) by
    rw [e];unfold level;push_cast; field_simp;ring]

theorem aligned_width (hb : 0 < β) {i k m : ℕ} (e : k=i+m) :
    width (flowScale β (level k i)) m = width β k := by
  have a : level k i < 1 := by
    rw [level,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (by omega : i < k+1)
  apply (sq_eq_sq₀ (by unfold width flowScale; positivity) (by unfold width; positivity)).mp
  unfold width
  rw [clock_cell β a.le,div_pow,Real.sq_sqrt (by positivity),e,level]
  push_cast;field_simp;ring

def trailing (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (k i : ℕ) :=
  suffix (terminalLog Γ β X 1) (slabMass α k) (width β k) (k+1) i

variable [IsProbabilityMeasure α]

theorem modulus_positive (s : ℝ) : 0 ≤ heatModulus s := by
  have h := modulus_le (s:=0) (t:=s) (by simp)
  rwa [heatModulus,step_zero,abs_zero] at h

theorem grid_error (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) {i : ℕ} (hi : i ≤ k+1) (x : ℝ) :
    |trailing Γ β X α k i x - backwardHeat Γ β X α (level k i) x| ≤ 2*heatModulus (width β k) := by
  have h := terminal_controlled hg hb X
  have j := terminal_unit hg hb X 1
  rcases hi.eq_or_lt with u|u
  · subst i
    rw [level_top]
    have a := moving_end (α:=α) h j β 1 x
    rw [flowScale,sub_self,mul_zero,Real.sqrt_zero,heatModulus,step_zero,abs_zero,
      abs_nonpos_iff,sub_eq_zero] at a
    change backwardHeat Γ β X α 1 x = _ at a
    rw [a,trailing,suffix,Nat.sub_self]
    change |terminalLog Γ β X 1 x-terminalLog Γ β X 1 x| ≤ _
    rw [sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (modulus_positive _)
  let m := k-i
  have e : k=i+m := by unfold m;omega
  have v := continuum_bounds h j (flowScale β (level k i)) (rescaledLaw (level k i) α) x m
  have y := aligned_width hb e
  unfold treeSite at v
  unfold width at y
  simp_rw [y] at v
  rw [trailing,suffix,show k+1-i=m+1 by omega,tower_masses _ _ _ (aligned_mass α e),
    backwardHeat,width,abs_of_nonneg (sub_nonneg.mpr v.1)]
  exact sub_le_iff_le_add'.mpr v.2
-- REPORTS
end SK
end
end
#check SK.tower_masses
#print axioms SK.tower_masses
#check SK.aligned_mass
#print axioms SK.aligned_mass
#check SK.aligned_width
#print axioms SK.aligned_width
#check SK.modulus_positive
#print axioms SK.modulus_positive
#check SK.grid_error
#print axioms SK.grid_error
