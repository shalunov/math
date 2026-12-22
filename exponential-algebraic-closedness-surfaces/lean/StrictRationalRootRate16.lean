module
public import StrictValuedStar16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14
variable {I:Type} [Fintype I] [Nonempty I]
/-- Two distinct terms of any finite, everywhere nonzero vanishing sum
have comparable norms with a constant depending only on their count. -/
theorem comparable_pair (g:I→ℂ) (nz:∀i,g i≠0) (rel:∑i,g i=0):
    ∃i j:I,i≠j ∧ ‖g j‖≤‖g i‖ ∧ ‖g i‖≤(Fintype.card I:ℝ)*‖g j‖:=by
  classical
  obtain ⟨i,_,great⟩:=Finset.univ.exists_max_image (fun k=>‖g k‖) Finset.univ_nonempty
  let T:=Finset.univ.erase i
  have sum:∑k∈T,g k= -g i:=eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans rel)
  have ne:T.Nonempty:=by
    by_contra h;rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at sum
    exact nz i (by simpa using sum.symm)
  obtain ⟨j,mj,second⟩:=T.exists_max_image (fun k=>‖g k‖) ne
  refine ⟨i,j,(Finset.mem_erase.mp mj).1.symm,great _ (Finset.mem_univ j),?_⟩
  have s:‖g i‖≤∑k∈T,‖g k‖:=by simpa only [sum,norm_neg] using (norm_sum_le T g)
  refine s.trans ((T.sum_le_card_nsmul _ _ second).trans ?_)
  rw [nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (by exact_mod_cast T.card_le_univ) (norm_nonneg _)

def newtonRate (a:I→ℤ) (e:I→ℕ) (i j:I):ℚ:=((a j:ℚ)-a i)/((e i:ℚ)-e j)
/-- Roots of a nonzero univariate polynomial with controlled Laurent
coefficient orders are within bounded logarithmic distance of one of
finitely many rational slopes. Works on a single fibre, no choice of
Puiseux expansion or uniform unit root is assumed. -/
theorem newton_root_bound (a:I→ℤ) (e:I→ℕ) (inj:Function.Injective e)
    (g:I→ℂ) (nz:∀i,g i≠0) (z:ℂ) (zn:z≠0) (t B:ℝ) (bp:0≤B)
    (ord:∀i,|Real.log ‖g i‖-t*(a i:ℝ)|≤B) (root:∑i,g i*z^(e i)=0):
    ∃i j:I,i≠j ∧ |Real.log ‖z‖-t*(newtonRate a e i j:ℝ)|≤2*B+Real.log (Fintype.card I):=by
  let G(i:I):=g i*z^(e i)
  have gn(i):G i≠0:=mul_ne_zero (nz i) (pow_ne_zero _ zn)
  obtain ⟨i,j,ne,large,small⟩:=comparable_pair G gn root
  have pos:0<(Fintype.card I:ℝ):=by exact_mod_cast Fintype.card_pos
  have nlog:0≤Real.log (Fintype.card I):=Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α:=I))
  have gap:|Real.log ‖G i‖-Real.log ‖G j‖|≤Real.log (Fintype.card I):=by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (gn j)) large)),sub_le_iff_le_add]
    have ineq:=Real.log_le_log (norm_pos_iff.mpr (gn i)) small
    rwa [Real.log_mul pos.ne' (norm_ne_zero_iff.mpr (gn j))] at ineq
  have eq(k):Real.log ‖G k‖=Real.log ‖g k‖+(e k:ℝ)*Real.log ‖z‖:=by
    rw [show G k=g k*z^(e k) from rfl,norm_mul,norm_pow,Real.log_mul (norm_ne_zero_iff.mpr (nz _)) (pow_ne_zero _ (norm_ne_zero_iff.mpr zn)),Real.log_pow]
  rw [eq,eq] at gap
  have main:|((e i:ℝ)-e j)*Real.log ‖z‖-t*((a j:ℝ)-a i)|≤2*B+Real.log (Fintype.card I):=by
    obtain ⟨g1,g2⟩:=abs_le.mp gap;obtain ⟨i1,i2⟩:=abs_le.mp (ord i);obtain ⟨j1,j2⟩:=abs_le.mp (ord j)
    apply abs_le.mpr;constructor <;> nlinarith
  have diff:e i≠e j:=fun h=>ne (inj h)
  have lower:1≤|((e i:ℝ)-e j)|:=by
    rcases lt_or_gt_of_ne diff with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le))];have hh:e i+1≤e j:=h;exact_mod_cast (show (1:ℤ)≤ -(e i-e j:ℤ) by omega)
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))];exact_mod_cast (show (1:ℤ)≤(e i-e j:ℤ) by omega)
  have den:(e i:ℝ)-e j≠0:=sub_ne_zero.mpr (by exact_mod_cast diff)
  have idn:((e i:ℝ)-e j)*(Real.log ‖z‖-t*(newtonRate a e i j:ℝ))=((e i:ℝ)-e j)*Real.log ‖z‖-t*((a j:ℝ)-a i):=by
    simp only [newtonRate,Rat.cast_div,Rat.cast_sub,Rat.cast_intCast,Rat.cast_natCast];field_simp [den]
  rw [←idn,abs_mul] at main
  refine ⟨i,j,ne,?_⟩
  exact (le_mul_of_one_le_left (abs_nonneg _) lower).trans main
end EAC.ResultI.Phase15
end

