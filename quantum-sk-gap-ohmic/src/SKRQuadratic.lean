module
public import SKRRecur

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

def dualMatrix (hb : 0 < β) (x : CloneRetained) (r : Fin m → ℕ) (w : Fin m × Fin m) :=
  if w.1 = w.2 then (1:ℝ) else cloneRetainedScalar hb x (r w.1) (r w.2)

def dualPair (hb : 0 < β) (x : CloneRetained) (j : ℕ) (r : Fin m → ℕ) (v : Fin m → ℝ) :=
  ∑ l, v l * cloneRetainedScalar hb x j (r l)

theorem dual_extend_quad
    (sym : ∀ a b, cloneRetainedScalar hb x a b = cloneRetainedScalar hb x b a)
    (a : ℕ) (r : Fin m → ℕ) (v : Fin m → ℝ) (t : ℝ) :
    reflectPanelQuad (Fin.cons t v : Fin (m+1) → ℝ)
      (dualMatrix hb x (Fin.cons a r)) =
    t^2 + 2*t*dualPair hb x a r v + reflectPanelQuad v (dualMatrix hb x r) := by
  simp only [reflectPanelQuad,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,dualMatrix,
    ↓reduceIte,show ∀ i : Fin m, (0:Fin (m+1)) ≠ i.succ from fun i => (Fin.succ_ne_zero i).symm,Fin.succ_ne_zero,Fin.succ_inj,Finset.sum_add_distrib]
  have e := fun l => sym (r l) a
  simp_rw [e]
  unfold dualPair
  rw [Finset.mul_sum]
  simp only [show ∀ i, t*v i*cloneRetainedScalar hb x a (r i) =
    t*(v i*cloneRetainedScalar hb x a (r i)) by intros; ring,
    show ∀ i, v i*t*cloneRetainedScalar hb x a (r i) =
    t*(v i*cloneRetainedScalar hb x a (r i)) by intros; ring,← Finset.mul_sum]
  ring

theorem dual_extend_pair (hb : 0 < β) (x : CloneRetained) (j a : ℕ) (r : Fin m → ℕ)
    (t u : ℝ) (v : Fin m → ℝ) :
    dualPair hb x j (Fin.cons a r : Fin (m+1) → ℕ) (Fin.cons t (fun i => u*v i)) =
      t*cloneRetainedScalar hb x j a + u*dualPair hb x j r v := by
  simp only [dualPair,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc,Finset.mul_sum]

theorem dual_pair_scale (hb : 0 < β) (x : CloneRetained) (j : ℕ) (r : Fin m → ℕ)
    (u : ℝ) (v : Fin m → ℝ) :
    dualPair hb x j r (fun i => u*v i) = u*dualPair hb x j r v := by
  simp only [dualPair,mul_assoc,Finset.mul_sum]

-- REPORTS
end SK
end
end
#check SK.dual_extend_quad
#print axioms SK.dual_extend_quad
#check SK.dual_extend_pair
#print axioms SK.dual_extend_pair
#check SK.dual_pair_scale
#print axioms SK.dual_pair_scale
