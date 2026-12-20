module
public import SKTaylor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Complex
def residual (Γ β x : ℝ) (n : ℕ) (alt : Bool) (k : ℕ) (r s t : ℝ) : Moments := fun a b c =>
  realMom Γ β x n alt r s t a b c - poly x r s t (mom Γ β n alt) k a b c

def budget (L x : ℝ) (k : ℕ) (u : ℝ) := L*(3*|x| *u)^k/(k.factorial:ℝ)

theorem budget_deriv (L x : ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (budget L x (k+1)) (3*|x| *budget L x k u) u := by
  have g := ((((hasDerivAt_id' u).const_mul (3*|x|)).pow (k+1)).const_mul L).div_const
    ((k+1).factorial:ℝ)
  convert g using 1 <;> try rfl
  simp only [budget,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.add_sub_cancel]
  field_simp

theorem res_propagate {a b L x : ℝ} {k : ℕ} {f g : ℝ → ℂ} (hab : a ≤ b)
    (h : ∀ u, HasDerivAt f (g u) u)
    (init : ‖f a‖ ≤ budget L x (k+1) a)
    (cap : ∀ u, a ≤ u → ‖g u‖ ≤ 3*|x| *budget L x k u) :
    ‖f b‖ ≤ budget L x (k+1) b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u _ => (h u).continuousAt.continuousWithinAt)
    (fun u _ => (h u).hasDerivWithinAt) init (budget_deriv _ _ _)
    (fun u hu => cap u hu.1) (Set.right_mem_Icc.mpr hab)

variable {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) (x : ℝ) (n : ℕ) (alt : Bool)
include hg hb

theorem resA (p : ℕ) (u : ℝ) (a b c : ℕ) :
    HasDerivAt (fun v => residual Γ β x n alt (p+1) v v v a b c)
      (I*x*(residual Γ β x n alt p u u u (a+1) b c +
        residual Γ β x n alt p u u u a (b+1) c +
        residual Γ β x n alt p u u u a b (c+1))) u := by
  have g := poly_deriv (hasDerivAt_id' u) (hasDerivAt_id' u) (hasDerivAt_id' u)
    x (mom Γ β n alt) p a b c
  have q := (realA hg hb x n alt u a b c).sub g
  convert q using 1 <;> try rfl
  simp [residual];ring

theorem resB (p : ℕ) (r u : ℝ) (b c : ℕ) :
    HasDerivAt (fun v => residual Γ β x n alt (p+1) r v v 0 b c)
      (I*x*(residual Γ β x n alt p r u u 0 (b+1) c +
        residual Γ β x n alt p r u u 0 b (c+1))) u := by
  have g := poly_deriv (hasDerivAt_const u r) (hasDerivAt_id' u) (hasDerivAt_id' u)
    x (mom Γ β n alt) p 0 b c
  have q := (realB hg hb x n alt r u b c).sub g
  convert q using 1 <;> try rfl
  simp [residual];ring

theorem resC (p : ℕ) (r s u : ℝ) (c : ℕ) :
    HasDerivAt (fun v => residual Γ β x n alt (p+1) r s v 0 0 c)
      (I*x*(residual Γ β x n alt p r s u 0 0 (c+1))) u := by
  have g := poly_deriv (hasDerivAt_const u r) (hasDerivAt_const u s) (hasDerivAt_id' u)
    x (mom Γ β n alt) p 0 0 c
  have q := (realC hg hb x n alt r s u c).sub g
  convert q using 1 <;> try rfl
  simp [residual];ring

-- REPORTS
end SK
end
end
#check SK.budget_deriv
#print axioms SK.budget_deriv
#check SK.res_propagate
#print axioms SK.res_propagate
#check SK.resA
#print axioms SK.resA
#check SK.resB
#print axioms SK.resB
#check SK.resC
#print axioms SK.resC
