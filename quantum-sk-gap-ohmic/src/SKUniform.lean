module
public import SKEvolve

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Matrix Complex

def scaleK (Γ β : ℝ) (N : ℕ) := (1+gevreyC Γ β 2)^N * (↑(2*N).factorial:ℝ)
def admissible (Γ β : ℝ) (N n : ℕ) := 0 < n ∧ errorK Γ β 2 (2*N) / n ≤ 1

theorem scale_ge (Γ β : ℝ) (N : ℕ) : 1 ≤ scaleK Γ β N :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (gevrey_nn Γ β 2)))
    (by exact_mod_cast Nat.factorial_pos (2*N))

theorem large_volume (Γ β : ℝ) (N : ℕ) : ∀ᶠ n in atTop, admissible Γ β N n :=
  (eventually_gt_atTop 0).and (((tendsto_const_nhds (x := errorK Γ β 2 (2*N))).div_atTop
    tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds zero_lt_one))

variable {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β)
include hg hb
theorem evolve_bound {N : ℕ} (hn : admissible Γ β N n) (x : ℝ) (P : Frozen n)
    (w : Word S) (hs : S.card ≤ 2) (hw : w.order = N) (u : ℝ) :
    ‖evolve Γ β x P w u‖ ≤ 3 * scaleK Γ β N := by
  let L := scaleK Γ β N
  have hl : 1 ≤ L := scale_ge Γ β N
  have lp : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have v := gevrey_at hn.1 hg hb (w.adj.mul w) hs
  rw [show (w.adj.mul w).order = 2*N by simp [Word.order,hw,two_mul]] at v
  have t : (∫ J, pay Γ β w J ∂bondLaw n) =
      (averaged Γ β (fun J => (w.adj.mul w).eval Γ J)).re :=
    integral_re (microscopic_word hg hb (w.adj.mul w)).1
  have a : (∫ J, pay Γ β w J ∂bondLaw n) ≤ L^2 + 1 := by
    rw [t]
    refine (re_le_norm _).trans (v.trans (add_le_add ?_ hn.2))
    unfold L scaleK
    rw [mul_pow,←pow_mul, Nat.mul_comm N 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gevrey_nn _ _ _)
      (le_add_of_nonneg_left zero_le_one) _) (sq_nonneg _)
  have c := integrable_const (μ := bondLaw n) L
  have d := (pay_int hg hb w).const_mul L⁻¹
  have q := norm_integral_le_of_norm_le (c.add d)
    (Eventually.of_forall fun J => sample_cap Γ β x P w u J lp)
  simp only [Pi.add_apply] at q
  rw [integral_add c d,integral_const_mul,integral_const,probReal_univ,one_smul] at q
  refine q.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left a (by positivity))).trans ?_)
  change L + L⁻¹ * (L^2+1) ≤ 3*L
  rw [inv_mul_eq_div,←le_sub_iff_add_le',div_le_iff₀ lp]
  nlinarith

theorem evolve_split (x : ℝ) (P : Frozen n) (u : ℝ) (w a b : Word S)
    (h : ∀ J, w.eval Γ J = a.eval Γ J + b.eval Γ J) :
    evolve Γ β x P w u = evolve Γ β x P a u + evolve Γ β x P b u := by
  unfold evolve
  rw [← integral_add (rot_int hg hb x P a u) (rot_int hg hb x P b u)]
  simp only [sampleRot,expectation,h,rot,mul_add,add_mul,trace_add]

theorem evo_mul (x : ℝ) (P : Frozen n) (u : ℝ) (a b : Word S) :
    evolve Γ β x P (a.mul b).ad u =
      evolve Γ β x P (a.ad.mul b) u + evolve Γ β x P (a.mul b.ad) u :=
  evolve_split hg hb x P u _ _ _ (fun J => delta_product Γ J _ _)

-- REPORTS
end SK
end
end
#check SK.scale_ge
#print axioms SK.scale_ge
#check SK.large_volume
#print axioms SK.large_volume
#check SK.evolve_bound
#print axioms SK.evolve_bound
#check SK.evolve_split
#print axioms SK.evolve_split
#check SK.evo_mul
#print axioms SK.evo_mul
