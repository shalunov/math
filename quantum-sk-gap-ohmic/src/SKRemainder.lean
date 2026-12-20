module
public import SKResidual

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Complex
theorem norm_triple {x L : ℝ} {a b c : ℂ} (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) (hc : ‖c‖ ≤ L) :
    ‖I*x*(a+b+c)‖ ≤ 3*|x| * L := by
  rw [norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc))
    (abs_nonneg x)).trans_eq (by ring)

theorem norm_double {x L : ℝ} {a b : ℂ} (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) :
    ‖I*x*(a+b)‖ ≤ 3*|x| * L := by
  simpa using norm_triple (x := x) ha hb (show ‖(0:ℂ)‖ ≤ L by rw [norm_zero];exact (norm_nonneg _).trans ha)

theorem norm_single {x L : ℝ} {a : ℂ} (ha : ‖a‖ ≤ L) :
    ‖I*x*a‖ ≤ 3*|x| * L := by
  simpa using norm_double (x := x) ha (show ‖(0:ℂ)‖ ≤ L by rw [norm_zero];exact (norm_nonneg _).trans ha)

variable {Γ β : ℝ} {N : ℕ} (hg : 0 ≤ Γ) (hb : 0 ≤ β)
  (hn : admissible Γ β N n) (x : ℝ) (alt : Bool)
include hg hb hn

theorem boundA (p : ℕ) (u : ℝ) (hu : 0 ≤ u) (a b c : ℕ)
    (he : a+b+c+p = N) :
    ‖residual Γ β x n alt p u u u a b c‖ ≤ budget (3*scaleK Γ β N) x p u := by
  induction p generalizing u a b c with
  | zero =>
    simpa [residual,zero_poly,budget] using capA hg hb x n alt u a b c hn (by omega)
  | succ p ih =>
    refine res_propagate hu (fun v => resA hg hb x n alt p v a b c) ?_ ?_
    · simp [residual,real_origin,poly_zero,budget]
    intro v hv
    exact norm_triple (ih v hv (a+1) b c (by omega))
      (ih v hv a (b+1) c (by omega))
      (ih v hv a b (c+1) (by omega))

theorem boundB (p : ℕ) (r u : ℝ) (hr : 0 ≤ r) (hu : r ≤ u) (b c : ℕ)
    (he : b+c+p = N) :
    ‖residual Γ β x n alt p r u u 0 b c‖ ≤ budget (3*scaleK Γ β N) x p u := by
  induction p generalizing u b c with
  | zero =>
    simpa [residual,zero_poly,budget] using capB hg hb x n alt r u b c hn (by omega)
  | succ p ih =>
    refine res_propagate hu (fun v => resB hg hb x n alt p r v b c) ?_ ?_
    · exact boundA hg hb hn x alt (p+1) r hr 0 b c (by omega)
    intro v hv
    exact norm_double (ih v hv (b+1) c (by omega))
      (ih v hv b (c+1) (by omega))

theorem boundC (p : ℕ) (r s u : ℝ) (hr : 0 ≤ r) (hs : r ≤ s) (hu : s ≤ u) (c : ℕ)
    (he : c+p = N) :
    ‖residual Γ β x n alt p r s u 0 0 c‖ ≤ budget (3*scaleK Γ β N) x p u := by
  induction p generalizing u c with
  | zero =>
    simpa [residual,zero_poly,budget] using capC hg hb x n alt r s u c hn (by omega)
  | succ p ih =>
    refine res_propagate hu (fun v => resC hg hb x n alt p r s v c) ?_ ?_
    · exact boundB hg hb hn x alt (p+1) r s hr hs 0 c (by omega)
    intro v hv
    exact norm_single (ih v hv (c+1) (by omega))

-- REPORTS
end SK
end
end
#check SK.norm_triple
#print axioms SK.norm_triple
#check SK.norm_double
#print axioms SK.norm_double
#check SK.norm_single
#print axioms SK.norm_single
#check SK.boundA
#print axioms SK.boundA
#check SK.boundB
#print axioms SK.boundB
#check SK.boundC
#print axioms SK.boundC
