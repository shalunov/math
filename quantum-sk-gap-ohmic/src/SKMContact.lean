module
public import SKMPointMove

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

def PointVariation (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (S : ℝ → ℝ) :=
  ∀ u : ↥Band, 0 ≤ u.val → ∃ P : ℝ → ℝ,
    (∀ e ∈ Set.Icc (0:ℝ) 1, Tendsto (scalarPrice Γ β X (pointMove α u e)) atTop (𝓝 (P e))) ∧
    HasDerivWithinAt P (β^2/2 * (scalarPotential S u.val -
      ∫ y, scalarPotential S y.val ∂α)) (Set.Icc (0:ℝ) 1) 0

theorem average_le_point (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    (g : ScalarValue Γ hb D X (overlapMarginal ρ) L)
    (f : L ≤ physicalF Γ β X)
    (b : ScalarUpper Γ β X)
    (v1 : PointVariation Γ β X (overlapMarginal ρ) S)
    (hr : t ∈ Set.Icc (0:ℝ) 1) :
    (∫ y, scalarPotential S y.val ∂overlapMarginal ρ) ≤ scalarPotential S t := by
  let u : ↥Band := ⟨t,by linarith [hr.1],hr.2⟩
  obtain ⟨P,hP,hD⟩ := v1 u hr.1
  have e : (1:ℝ)-0 ∈ posTangentConeAt (Set.Icc (0:ℝ) 1) 0 :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc zero_le_one])
  have j := (move_minimum hg hb s a g f b (u:=u) hr.1 hP).localize.hasFDerivWithinAt_nonneg
    hD.hasFDerivWithinAt e
  change 0 ≤ ((1:ℝ)-0) * (β^2/2 * (scalarPotential S u.val - ∫ y, scalarPotential S y.val ∂overlapMarginal ρ)) at j
  simp only [sub_zero,one_mul] at j
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right j (by positivity))

theorem support_contact [IsProbabilityMeasure α] (hS : Continuous S)
    (a : AdmissibleTop hb D α z)
    (p : ∀ t ∈ Set.Icc (0:ℝ) 1, (∫ y, scalarPotential S y.val ∂α) ≤ scalarPotential S t)
    (x : ℝ) (hx : x ∈ lawSupport α) :
    IsMinOn (scalarPotential S) (Set.Icc (0:ℝ) 1) x := by
  let F := fun y : ↥Band => scalarPotential S y.val
  let c := ∫ y, F y ∂α
  have hc : Continuous F :=
    (continuous_iff_continuousAt.mpr fun y => (potential_deriv hS y).continuousAt).comp
      continuous_subtype_val
  have i := compact_int α hc
  have n : ∀ᵐ y ∂α, 0 ≤ F y - c := by
    filter_upwards [Measure.support_mem_ae] with y hy
    exact sub_nonneg.mpr (p _ (support_unit a ⟨y,hy,rfl⟩))
  have e : ∀ᵐ y ∂α, F y - c = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae n (i.sub (integrable_const c))).mp (by
      rw [integral_sub i (integrable_const c),integral_const,probReal_univ,one_smul,sub_self])
  obtain ⟨y,hy,rfl⟩ := hx
  have j : F y - c = 0 := Measure.support_subset_of_isClosed
    (isClosed_eq (hc.sub continuous_const) continuous_const) e hy
  intro r hr
  exact (sub_eq_zero.mp j).le.trans (p r hr)

theorem selected_contact (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    (g : ScalarValue Γ hb D X (overlapMarginal ρ) L)
    (f : L ≤ physicalF Γ β X)
    (b : ScalarUpper Γ β X) (hS : Continuous S)
    (v1 : PointVariation Γ β X (overlapMarginal ρ) S)
    (x : ℝ) (hx : x ∈ lawSupport (overlapMarginal ρ)) :
    IsMinOn (scalarPotential S) (Set.Icc (0:ℝ) 1) x :=
  support_contact hS a (fun _ => average_le_point hg hb s a g f b v1) x hx

-- REPORTS
end SK
end
end
#check SK.average_le_point
#print axioms SK.average_le_point
#check SK.support_contact
#print axioms SK.support_contact
#check SK.selected_contact
#print axioms SK.selected_contact
