module
public import SKSlices

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

open scoped Matrix.Norms.Operator
open Matrix
variable {n : ℕ}

theorem trace_limit {I : Type} [Fintype I] {F : ℕ → Mat I} {B : Mat I}
    (h : Tendsto F atTop (𝓝 B)) :
    Tendsto (fun k => trace (F k)) atTop (𝓝 (trace B)) :=
  ((continuous_id (X := Mat I)).matrix_trace.tendsto B).comp h

theorem join (g : Sample n) (Γ : ℝ) (u v : ℂ) :
    energyExp (H g Γ) u * energyExp (H g Γ) v = energyExp (H g Γ) (u + v) := by
  unfold energyExp
  rw [add_smul]
  exact (NormedSpace.exp_add_of_commute
    (((Commute.refl (H g Γ)).smul_left u).smul_right v)).symm

theorem partition_ne (g : Sample n) (Γ β : ℝ) :
    trace (energyExp (H g Γ) (-(β : ℂ))) ≠ 0 := by
  rw [H,Z_trace (basis (energy g) Γ)]
  exact Complex.ofReal_ne_zero.mpr (partition_pos _ _).ne'

theorem inserted (g : Sample n) (Γ β t : ℝ) (i : Fin n) :
    corr (basis (energy g) Γ) β (Z i) t =
    trace (energyExp (H g Γ) (-((β-t : ℝ) : ℂ)) * Z i *
      energyExp (H g Γ) (-(t : ℂ)) * Z i) /
    trace (energyExp (H g Γ) (-((β-t : ℝ) : ℂ)) *
      energyExp (H g Γ) (-(t : ℂ))) := by
  rw [join,Complex.ofReal_sub, show -(β-t : ℂ) + -(t:ℂ) = -(β:ℂ) by ring]
  rw [corr,gibbs_formula,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    trace_smul, smul_eq_mul]
  unfold H
  rw [← H,join,show -(β:ℂ)+(t:ℂ) = -(β-t : ℂ) by ring, div_eq_inv_mul]

def twoArc (g : Sample n) (Γ β t : ℝ) (k : ℕ) (i : Fin n) :=
  trace (slices g Γ (β-t) k * Z i * slices g Γ t k * Z i) /
    trace (slices g Γ (β-t) k * slices g Γ t k)

theorem arcs (g : Sample n) (Γ β t : ℝ) (i : Fin n) :
    Tendsto (fun k => twoArc g Γ β t k i) atTop (𝓝 (corr (basis (energy g) Γ) β (Z i) t)) := by
  rw [inserted]
  have hu := trotter g Γ (β-t)
  have hv := trotter g Γ t
  have hz : Tendsto (fun _ : ℕ => Z i) atTop (𝓝 (Z i)) := tendsto_const_nhds
  apply (trace_limit (((hu.mul hz).mul hv).mul hz)).div (trace_limit (hu.mul hv))
  rw [join,Complex.ofReal_sub,show -(β-t : ℂ) + -(t:ℂ) = -(β:ℂ) by ring]
  exact partition_ne _ _ _

theorem sliced_response (hn : 0 < n) (g : Sample n) {Γ : ℝ} (hΓ : 0 < Γ) (β t : ℝ) :
    Tendsto (fun k => (∑ i, twoArc g Γ β t k i) / (n : ℂ)) atTop
      (𝓝 (∫ x, kms β t x ∂response g Γ β)) := by
  unfold response
  rw [← (finite_response hn g hΓ β).transform]
  exact (tendsto_finsetSum _ (fun i _ => arcs g Γ β t i)).div_const _

end SK
end
end

#check SK.trace_limit
#print axioms SK.trace_limit
#check SK.join
#print axioms SK.join
#check SK.partition_ne
#print axioms SK.partition_ne
#check SK.inserted
#print axioms SK.inserted
#check SK.arcs
#print axioms SK.arcs
#check SK.sliced_response
#print axioms SK.sliced_response
