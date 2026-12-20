module
public import SKMRealSupport

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {z : ↥Band} {hb : 0 < β}

open ScalarCascade
open scoped ProbabilityTheory
variable {α : Measure ↥Band} {S : ℝ → ℝ} {u : ↥Band}

def pointMove (α : Measure ↥Band) (u : ↥Band) (e : ℝ) :=
  ENNReal.ofReal (1-e) • α + ENNReal.ofReal e • Measure.dirac u

theorem move_start (α : Measure ↥Band) (u : ↥Band) : pointMove α u 0 = α := by
  simp [pointMove]

theorem move_prob [IsProbabilityMeasure α] (u : ↥Band)
    (he : t ∈ Set.Icc (0:ℝ) 1) : IsProbabilityMeasure (pointMove α u t) := by
  constructor
  simp only [pointMove,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr he.2) he.1,sub_add_cancel,ENNReal.ofReal_one]

theorem move_positive (a : AdmissibleTop hb D α z) (hu : 0 ≤ u.val) (e : ℝ) :
    ∀ᵐ y ∂pointMove α u e, 0 ≤ y.val := by
  apply ae_add_measure_iff.mpr
  constructor
  · exact Measure.ae_smul_measure (by filter_upwards [Measure.support_mem_ae] with y h; exact (a.2.1 y h).1) _
  · exact Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact hu) _

def ScalarUpper (Γ β : ℝ) (X : Kern) :=
  ∀ (α : Measure ↥Band), IsProbabilityMeasure α → (∀ᵐ z ∂α, 0 ≤ z.val) →
    ∀ k, physicalF Γ β X ≤ scalarPrice Γ β X α k

theorem pressure_sandwich (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    (g : ScalarValue Γ hb D X (overlapMarginal ρ) L)
    (f : L ≤ physicalF Γ β X)
    (b : ScalarUpper Γ β X) :
    L = physicalF Γ β X :=
  le_antisymm f (ge_of_tendsto (price_mesh_limit hg hb s a g)
    (Eventually.of_forall (b _ inferInstance (by filter_upwards [Measure.support_mem_ae] with y hy; exact (a.2.1 y hy).1))))

theorem move_minimum (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    (g : ScalarValue Γ hb D X (overlapMarginal ρ) L)
    (f : L ≤ physicalF Γ β X)
    (b : ScalarUpper Γ β X) (hu : 0 ≤ u.val)
    {P : ℝ → ℝ} (hP : ∀ e ∈ Set.Icc (0:ℝ) 1,
      Tendsto (scalarPrice Γ β X (pointMove (overlapMarginal ρ) u e)) atTop (𝓝 (P e))) :
    IsMinOn P (Set.Icc (0:ℝ) 1) 0 := by
  have c := hP 0 (by simp)
  rw [move_start] at c
  intro e he
  exact (tendsto_nhds_unique c (price_mesh_limit hg hb s a g)).le.trans (f.trans
    (ge_of_tendsto (hP e he) (Eventually.of_forall
      (b _ (move_prob u he) (move_positive a hu e)))))

-- REPORTS
end SK
end
end
#check SK.move_start
#print axioms SK.move_start
#check SK.move_prob
#print axioms SK.move_prob
#check SK.move_positive
#print axioms SK.move_positive
#check SK.pressure_sandwich
#print axioms SK.pressure_sandwich
#check SK.move_minimum
#print axioms SK.move_minimum
