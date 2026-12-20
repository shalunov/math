module
public import SKSplitSample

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

def symEdge (u : Edges m) (p : Fin m × Fin m) : ℝ :=
  if h : p.1.val < p.2.val then (u ⟨p,h⟩).val else
  if h : p.2.val < p.1.val then (u ⟨(p.2,p.1),h⟩).val else 0

def scalarBlock (hb : 0 < β) (D : Kern) (u : Edges m) (p : Fin m × Fin m) : Kern :=
  if p.1 = p.2 then D else symEdge u p • probeMark hb 0

def zPanel (hb : 0 < β) (D : Kern) (u : Edges m) (y : Fin m → History 1) : CovPanel m :=
  fun p => β^2 * inner ℝ (scalarBlock hb D u p) (Rblock β (y p.1) (y p.2))

def yPanel (hb : 0 < β) (D : Kern) (u : Edges m) : CovPanel m :=
  fun p => β^2/2 * ‖scalarBlock hb D u p‖^2

def covBound (β : ℝ) (D : Kern) := β^2*(‖D‖+2)^2

theorem sym_edge_cont (p : Fin m × Fin m) : Continuous (fun u : Edges m => symEdge u p) := by
  unfold symEdge
  split_ifs <;> fun_prop

theorem block_cont (hb : 0 < β) (D : Kern) (p : Fin m × Fin m) :
    Continuous (fun u : Edges m => scalarBlock hb D u p) := by
  unfold scalarBlock
  split_ifs
  · exact continuous_const
  exact (sym_edge_cont p).smul continuous_const

theorem scalar_block_bound (hb : 0 < β) (D : Kern) (u : Edges m) (p : Fin m × Fin m) :
    ‖scalarBlock hb D u p‖ ≤ ‖D‖+1 := by
  have h : |symEdge u p| ≤ 1 := by
    unfold symEdge
    split_ifs with a b
    · exact abs_le.mpr (u ⟨p,a⟩).property
    · exact abs_le.mpr (u ⟨(p.2,p.1),b⟩).property
    simp
  rw [scalarBlock]
  split_ifs
  · linarith
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_one₀ h (norm_nonneg _) (probe_cap hb 0)).trans (by simp)

theorem static_project (hb : 0 < β) (p q : History n) :
    inner ℝ (probeMark hb 0) (Rblock β p q) = staticCoord β (p,q) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(osc_mem hb 0).coeFn_toLp,(cross_mem β p q).coeFn_toLp] with y l a
  simp only [Real.inner_apply,Rblock,probeMark,l,a,oscillator,abs_zero,thermal_zero,one_mul]

theorem zpanel_meas (hb : 0 < β) (D : Kern) (m : ℕ) :
    Measurable (Function.uncurry (zPanel (m:=m) hb D)) := by
  apply measurable_pi_lambda
  rintro ⟨i,j⟩
  simp only [Function.uncurry,zPanel,scalarBlock]
  split_ifs with h
  · subst j
    exact measurable_const.mul ((test_meas 1 β D).comp (f:=fun z : Edges m × (Fin m → History 1) =>
      z.2 i) (by fun_prop))
  simp_rw [real_inner_smul_left,static_project hb]
  exact measurable_const.mul (((sym_edge_cont _).measurable.comp measurable_fst).mul
    ((static_tame β 1).1.comp (f:=fun z : Edges m × (Fin m → History 1) => (z.2 i,z.2 j)) (by fun_prop)))

theorem zpanel_cont (hb : 0 < β) (D : Kern) (y : Fin m → History 1) :
    Continuous (fun u => zPanel hb D u y) :=
  continuous_pi fun p => continuous_const.mul ((block_cont hb D p).inner continuous_const)

theorem ypanel_cont (hb : 0 < β) (D : Kern) (m : ℕ) : Continuous (yPanel (m:=m) hb D) :=
  continuous_pi fun p => continuous_const.mul ((block_cont hb D p).norm.pow 2)

-- REPORTS
end SK
end
end
#check SK.sym_edge_cont
#print axioms SK.sym_edge_cont
#check SK.block_cont
#print axioms SK.block_cont
#check SK.scalar_block_bound
#print axioms SK.scalar_block_bound
#check SK.static_project
#print axioms SK.static_project
#check SK.zpanel_meas
#print axioms SK.zpanel_meas
#check SK.zpanel_cont
#print axioms SK.zpanel_cont
#check SK.ypanel_cont
#print axioms SK.ypanel_cont
