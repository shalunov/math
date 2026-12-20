module
public import SKRQuadratic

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

def dualRegular (hb : 0 < β) (x : CloneRetained) (j : ℕ) :=
    (∀ a b, cloneRetainedScalar hb x a b = cloneRetainedScalar hb x b a) ∧
    BddAbove (cloneDualRadiusCandidates hb x j)

theorem dual_regular (h : retainedAlong hg hb N i ρ) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j, dualRegular hb x j := by
  filter_upwards [clone_original_retained_scalar_symmetry hg hb N i h.2,
    clone_actual_reflected_dual_radius_lower hg hb N h.1 i h.2] with x s f
  intro j
  refine ⟨s,cloneCanonicalLag Γ hb (x.1 (j,j)) (β/2),fun y hy => ?_⟩
  obtain ⟨m,r,hr,v,rfl⟩ := hy
  have hU : β/4 ∈ Set.Icc (0:ℝ) (β/2) := ⟨by positivity,by linarith⟩
  have e := f j 1 m r hr (fun _ => β/4) (fun _ => 1) v (fun _ => hU)
  simpa [reflectPanelQuad,show β/4+β/4=β/2 by ring] using e

theorem dual_variation (h : dualRegular hb x j) (r : Fin m ↪ ℕ) (hr : ∀ i, r i ≠ j)
    (v : Fin m → ℝ) (t : ℝ) (e : a ≠ j) (w : a ∉ Set.range r) :
    (1-t)^2 * (2*dualPair hb x j r v - reflectPanelQuad v (dualMatrix hb x r)) +
    2*t*cloneRetainedScalar hb x j a - t^2 +
    2*t*(1-t)*(dualPair hb x j r v - dualPair hb x a r v) ≤ cloneActualDualRadius hb x j := by
  let R : Fin (m+1) ↪ ℕ := ⟨Fin.cons a r, Fin.cons_injective_of_injective w r.injective⟩
  let V : Fin (m+1) → ℝ := Fin.cons t (fun i => (1-t)*v i)
  have u : ∀ i, R i ≠ j := by
    intro i
    cases i using Fin.cases with
    | zero => exact e
    | succ k => exact hr k
  have b : 2*dualPair hb x j R V - reflectPanelQuad V (dualMatrix hb x R)
      ∈ cloneDualRadiusCandidates hb x j := ⟨_,R,u,V,rfl⟩
  apply le_trans _ (le_csSup h.2 b)
  change _ ≤ 2*dualPair hb x j (Fin.cons a r : Fin (m+1) → ℕ) V -
    reflectPanelQuad V (dualMatrix hb x (Fin.cons a r))
  unfold V
  rw [dual_extend_pair, dual_extend_quad h.1,dual_pair_scale,clone_reflect_quad_scaled]
  exact le_of_eq (by ring)

theorem row_scalar (hb : 0 < β) (e : rowReturn x.1 j p) (u : a ≠ j) :
    Tendsto (fun n => cloneRetainedScalar hb x (p n) a) atTop (𝓝 (cloneRetainedScalar hb x j a)) :=
  (tendsto_const_nhds (x:=probeMark hb 0)).inner (e.2.2 a u)

theorem row_pair (hb : 0 < β) (e : rowReturn x.1 j p) (r : Fin m ↪ ℕ)
    (hr : ∀ i, r i ≠ j) (v : Fin m → ℝ) :
    Tendsto (fun n => dualPair hb x (p n) r v) atTop (𝓝 (dualPair hb x j r v)) :=
  tendsto_finsetSum _ fun i _ => (row_scalar hb e (hr i)).const_mul _

-- REPORTS
end SK
end
end
#check SK.dual_regular
#print axioms SK.dual_regular
#check SK.dual_variation
#print axioms SK.dual_variation
#check SK.row_scalar
#print axioms SK.row_scalar
#check SK.row_pair
#print axioms SK.row_pair
