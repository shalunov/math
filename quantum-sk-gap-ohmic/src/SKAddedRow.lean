module
public import SKCommonBath

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ γ : ℝ} {a : ℕ → ℝ} {K D : Kern}

def rowPoint (β : ℝ) (i : Fin n) (z : Duo n 1) (u : ℝ) :=
  spin z.1 i (β*u)*spin z.2 0 (β*u)

def rowLoad (β : ℝ) (i : Fin n) (z : Duo n 1) :=
  β / Real.sqrt (n+1) * ∫ u, rowPoint β i z u ∂clock

theorem row_joint (β : ℝ) (i : Fin n) : Tame (Function.uncurry (rowPoint β i)) := by
  refine ⟨?_,1,fun z => ?_⟩
  · exact ((spin_joint n i).comp (measurable_fst.fst.prodMk
      (measurable_const.mul measurable_snd))).mul ((spin_joint 1 0).comp
      (measurable_fst.snd.prodMk (measurable_const.mul measurable_snd)))
  · simp only [Function.uncurry,rowPoint,abs_mul,abs_spin,one_mul,le_rfl]

theorem row_tame (β : ℝ) (i : Fin n) : Tame (rowLoad β i) :=
  tame_mul (tame_const _) (tame_avg (row_joint β i) clock)

theorem solo_cross (β : ℝ) (p q : History 1) (y : ℝ × ℝ) :
    crossQ β p q y = spin p 0 (β*y.1)*spin q 0 (β*y.2) := by
  simp [crossQ,overlap,spin]

theorem solo_norm (β : ℝ) (p q : History 1) : ‖Rblock β p q‖^2 = 1 := by
  rw [cross_norm]
  have u (y : ℝ × ℝ) : crossQ β p q y ^ 2 = 1 := by
    rw [← sq_abs,solo_cross,abs_mul,abs_spin,abs_spin];norm_num
  simp [u]

theorem row_inner (β : ℝ) (p q : Duo n 1) :
    inner ℝ (Rblock β p.1 q.1) (Rblock β p.2 q.2) =
      (∑ i, (∫ t, rowPoint β i p t ∂clock) * ∫ t, rowPoint β i q t ∂clock) / n := by
  have j (i : Fin n) (z : Duo n 1) : Integrable (rowPoint β i z) clock :=
    tame_int (tame_row (row_joint β i) z)
  rw [L2.inner_def]
  simp_rw [← integral_prod_mul (μ:=clock) (ν:=clock) (rowPoint β _ p) (rowPoint β _ q)]
  rw [← integral_finsetSum _ (fun i _ => (j i p).mul_prod (j i q)),← integral_div]
  apply integral_congr_ae
  filter_upwards [(cross_mem β p.1 q.1).coeFn_toLp,(cross_mem β p.2 q.2).coeFn_toLp] with y a b
  simp only [Real.inner_apply,Rblock,a,b,solo_cross]
  simp only [crossQ,overlap,rowPoint,spin,div_mul_eq_mul_div,Finset.sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem row_cov (hn : 0 < n) (β : ℝ) (p q : Duo n 1) :
    ∑ i, rowLoad β i p * rowLoad β i q =
      β^2*cavityAmp n^2*inner ℝ (Rblock β p.1 q.1) (Rblock β p.2 q.2) := by
  simp only [rowLoad,mul_mul_mul_comm (β/Real.sqrt (n+1)) _ (β/Real.sqrt (n+1)),
    ← Finset.mul_sum,← sq,div_pow,Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1),row_inner,cavity_amp_sq]
  field_simp

-- REPORTS
end SK
end
end
#check SK.row_joint
#print axioms SK.row_joint
#check SK.row_tame
#print axioms SK.row_tame
#check SK.solo_cross
#print axioms SK.solo_cross
#check SK.solo_norm
#print axioms SK.solo_norm
#check SK.row_inner
#print axioms SK.row_inner
#check SK.row_cov
#print axioms SK.row_cov
