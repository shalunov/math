module
public import SKTDelay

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


theorem cell_vanish (β : ℝ) :
    Tendsto (fun k : ℕ => β / Real.sqrt ((k:ℝ)+1)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact (Real.tendsto_sqrt_atTop.comp h).const_div_atTop β

theorem modulus_vanish (β : ℝ) :
    Tendsto (fun k : ℕ => 2 * heatModulus (β / Real.sqrt ((k:ℝ)+1))) atTop (𝓝 0) := by
  let s := fun k : ℕ => β / Real.sqrt ((k:ℝ)+1)
  have h {v : ℝ} (a : |v| ≤ |β|) :
      belowMark (fun z => 0+|β| * |z|) (gaussianMark (fun x => |x|) v) := by
    have j := heat_control abs_control v
    exact ⟨j.1,fun y p => (j.2 y p).trans (by dsimp; gcongr)⟩
  have b (k) : |s k| ≤ |β| := by
    unfold s
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr (by simp))
  have a := branch_limit (private_major 0 |β|) (h (v:=0) (by simp))
    (fun k => h (b k)) (fun y p =>
      (show Tendsto (fun k => |y+s k*p|) atTop (𝓝 |y+0*p|) from
        (((cell_vanish β).mul_const p).const_add y).abs)) 1 0
  simp_rw [gaussian_branch abs_control.1,step_zero,abs_zero] at a
  simpa only [mul_zero,heatModulus,s] using a.const_mul 2

def continuumHeat (β : ℝ) (α : Measure ↥Band) (F : ℝ → ℝ) (x : ℝ) :=
  ⨅ k : ℕ, heatTower (slabMass α k) (treeSite β k) (k+1) F x

theorem continuum_bounds (h : controlledLog C F) (j : unitSlope F) (β : ℝ)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (x : ℝ) (k : ℕ) :
    continuumHeat β α F x ≤ heatTower (slabMass α k) (treeSite β k) (k+1) F x ∧
    heatTower (slabMass α k) (treeSite β k) (k+1) F x ≤
      continuumHeat β α F x + 2 * heatModulus (β / Real.sqrt ((k:ℝ)+1)) := by
  have a (m) := sub_le_iff_le_add.mpr (compare_towers h j β α k m x)
  exact ⟨ciInf_le ⟨_,Set.forall_mem_range.mpr a⟩ k,sub_le_iff_le_add.mp (le_ciInf a)⟩

theorem continuum_limit (h : controlledLog C F) (j : unitSlope F) (β : ℝ)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (x : ℝ) :
    Tendsto (fun k => heatTower (slabMass α k) (treeSite β k) (k+1) F x) atTop
      (𝓝 (continuumHeat β α F x)) := by
  have t := (modulus_vanish β).const_add (continuumHeat β α F x)
  rw [add_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun k => (continuum_bounds h j β α x k).1)
    (fun k => (continuum_bounds h j β α x k).2)

def continuumNum (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) :=
  continuumHeat β α (terminalLog Γ β X 1) 0

theorem numerator_continuum (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (α : Measure ↥Band) [IsProbabilityMeasure α] :
    Tendsto (numeratorSteps Γ β X α) atTop (𝓝 (continuumNum Γ β X α)) :=
  continuum_limit (terminal_controlled hg hb X) (terminal_unit hg hb X 1) β α 0

-- REPORTS
end SK
end
end
#check SK.cell_vanish
#print axioms SK.cell_vanish
#check SK.modulus_vanish
#print axioms SK.modulus_vanish
#check SK.continuum_bounds
#print axioms SK.continuum_bounds
#check SK.continuum_limit
#print axioms SK.continuum_limit
#check SK.numerator_continuum
#print axioms SK.numerator_continuum
