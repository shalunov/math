module
public import SKDecode

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}

theorem join_overlap (hm : 0 < m) (hn : 0 < n) (a c : Cube m) (b d : Cube n) :
    overlap (tensorSite m n (a,b)) (tensorSite m n (c,d)) =
      (1/((m:ℝ)+n)) * (m*overlap a c + n*overlap b d) := by
  unfold overlap
  rw [Fin.sum_univ_add,Nat.cast_add]
  simp only [s,show ∀ (x : Cube m) (y : Cube n),tensorSite m n (x,y) = Fin.append x y
    from fun _ _ => rfl,Fin.append_left,Fin.append_right]
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  ring

abbrev Duo (m n : ℕ) := History m × History n

def blend (β : ℝ) (p q : Duo m n) : Kern :=
  (1/((m:ℝ)+n)) • ((m:ℝ) • Rblock β p.1 q.1 + (n:ℝ) • Rblock β p.2 q.2)

theorem blend_ae (hb : 0 ≤ β) (hm : 0 < m) (hn : 0 < n) (p q : Duo m n) :
    ∀ᵐ y ∂clock2, blend β p q y =
      overlap (unrollRail (stitch β p) y.1) (unrollRail (stitch β q) y.2) := by
  let a := Rblock β p.1 q.1
  let b := Rblock β p.2 q.2
  filter_upwards [ae_clock,Lp.coeFn_smul (1/((m:ℝ)+n)) ((m:ℝ) • a + (n:ℝ) • b),
    Lp.coeFn_add ((m:ℝ) • a) ((n:ℝ) • b), Lp.coeFn_smul (m:ℝ) a,Lp.coeFn_smul (n:ℝ) b,
    (cross_mem β p.1 q.1).coeFn_toLp,(cross_mem β p.2 q.2).coeFn_toLp] with y h ha h1 h2 h3 h4 h5
  rw [unrollRail_stitch hb p h.1,unrollRail_stitch hb q h.2,join_overlap hm hn]
  change ((1/((m:ℝ)+n)) • ((m:ℝ) • a + (n:ℝ) • b) : Kern) y = _
  rw [ha,Pi.smul_apply,h1,Pi.add_apply,h2,h3,Pi.smul_apply,Pi.smul_apply]
  change _ * ((m:ℝ) * (cross_mem β p.1 q.1).toLp _ y + (n:ℝ) * (cross_mem β p.2 q.2).toLp _ y) = _
  rw [h4,h5]
  rfl

theorem mark_adds (hb : 0 ≤ β) (hm : 0 < m) (hn : 0 < n) (K : Kern) (p : Duo m n) :
    railMark K (stitch β p) =
      m * inner ℝ K (Qblock β p.1) + n * inner ℝ K (Qblock β p.2) := by
  have h : inner ℝ K (blend β p p) = ∫ y, K y * tile (stitch β p) y ∂clock2 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [blend_ae hb hm hn p p] with y hy
    simp only [Real.inner_apply,hy,tile,mul_comm]
  rw [railMark,← h,blend,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,Nat.cast_add,← mul_assoc,mul_one_div,div_self (by positivity),one_mul]
  rfl

def together (β : ℝ) (p : Duo m n) := rails β (stitch β p)
def apart (β : ℝ) (p : Duo m n) := Sum.elim (clockCoeff β p.1) (clockCoeff β p.2)

theorem joint_cov (hb : 0 ≤ β) (hm : 0 < m) (hn : 0 < n) (p q : Duo m n) :
    ∑ i, together β p i * together β q i =
      ((m:ℝ)+n)*(β^2/2)*‖blend β p q‖^2 := by
  unfold together rails
  rw [cross clock (by omega : 0 < m+n) β (unrollRail_m _) (unrollRail_m _),Nat.cast_add,
    ← real_inner_self_eq_norm_sq,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [blend_ae hb hm hn p q] with y h
  rw [Real.inner_apply,h,sq]

theorem joint_le (hb : 0 ≤ β) (hm : 0 < m) (hn : 0 < n) (p q : Duo m n) :
    ∑ i, together β p i * together β q i ≤ ∑ i, apart β p i * apart β q i := by
  rw [joint_cov hb hm hn,Fintype.sum_sum_type]
  simp only [apart,Sum.elim_inl,Sum.elim_inr,clockCoeff_product hm,clockCoeff_product hn]
  apply sub_nonneg.mp
  rw [blend,block_covariance_deficit hm hn]
  positivity

-- REPORTS
end SK
end
end
#check SK.join_overlap
#print axioms SK.join_overlap
#check SK.blend_ae
#print axioms SK.blend_ae
#check SK.mark_adds
#print axioms SK.mark_adds
#check SK.joint_cov
#print axioms SK.joint_cov
#check SK.joint_le
#print axioms SK.joint_le
