module
public import SKSupportClone

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

def fullTape (β : ℝ) (p : ℕ → History n) : ReplicaTape :=
  fun z => ⟨staticCoord β (p z.1,p z.2),abs_le.mp (static_abs ..)⟩

def repeatPanel (m : ℕ) (p : ReplicaPanel (m+1)) : ReplicaTape :=
  let i := fun j => if h : j < m+1 then (⟨j,h⟩ : Fin (m+1)) else 0
  fun z => p (i z.1,i z.2)

theorem repeat_limit (x : ReplicaTape) :
    Tendsto (fun m => repeatPanel m (firstPanel (m+1) x)) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro z
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop z.1,eventually_ge_atTop z.2] with m a b
  simp [repeatPanel,firstPanel,subPanel,a,b]

theorem panel_nonneg (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) {F : ReplicaPanel m → ℝ} (h : Continuous F)
    (l : ∀ (n : ℕ), 0 < n → ∀ p : Fin m → History n, 0 ≤ F (overlapPanel β p)) :
    0 ≤ F (firstPanel m x) := by
  let g := fun y => max 0 (-F y)
  have c : Continuous g := by unfold g;fun_prop
  have d : (∫ y, g (firstPanel m y) ∂ρ.toMeasure) = 0 := by
    apply tendsto_nhds_unique (s.sample Fin.val Fin.val_injective g c)
    have z (i : ℕ) : replicaAvg β Γ γ X (N i) (v i) g = 0 := by
      have r (p : Fin m → History (N i)) : g (overlapPanel β p) = 0 :=
        max_eq_left (neg_nonpos.mpr (l _ (s.matched.1.2.1 i).1 p))
      simp only [replicaAvg,testAvg,sampleTest,r,integral_zero]
    simp_rw [z];exact tendsto_const_nhds
  have hc := c.comp (first_panel_cont m)
  have z : ∀ᵐ y ∂ρ.toMeasure, g (firstPanel m y) = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => le_max_left _ _) (compact_int _ hc)).mp d
  have y : g (firstPanel m x) = 0 :=
    Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const) z hx
  exact neg_nonpos.mp ((le_max_right _ _).trans_eq y)

theorem support_test (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) {F : ReplicaTape → ℝ} (h : Continuous F)
    (l : ∀ (n : ℕ), 0 < n → ∀ p : ℕ → History n, 0 ≤ F (fullTape β p)) :
    0 ≤ F x := by
  apply ge_of_tendsto' (h.continuousAt.tendsto.comp (repeat_limit x))
  intro m
  refine panel_nonneg s hx (h.comp (show Continuous (repeatPanel m) by
    unfold repeatPanel;fun_prop)) ?_
  intro n hn p
  exact l n hn (fun j => p (if h : j < m+1 then ⟨j,h⟩ else 0))

theorem support_symmetry (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (i j : ℕ) :
    pairRead x i j = pairRead x j i := by
  have g (i j : ℕ) : pairRead x i j ≤ pairRead x j i := by
    apply sub_nonneg.mp
    refine support_test s hx ((pair_read_cont j i).sub (pair_read_cont i j)) ?_
    intro n _ p
    change 0 ≤ staticCoord β (p j,p i) - staticCoord β (p i,p j)
    rw [static_formula,static_formula]
    simp [mul_comm]
  exact le_antisymm (g i j) (g j i)

-- REPORTS
end SK
end
end
#check SK.repeat_limit
#print axioms SK.repeat_limit
#check SK.panel_nonneg
#print axioms SK.panel_nonneg
#check SK.support_test
#print axioms SK.support_test
#check SK.support_symmetry
#print axioms SK.support_symmetry
