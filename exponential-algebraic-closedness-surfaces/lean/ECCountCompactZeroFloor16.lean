module
public import ECCountUniformZeroFloor16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Metric MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Normal14 Return14 Phase15 StrictCone Freeze15
variable {n:ℕ}{V:Set (Point n)}
theorem joint_polynomial_floor {d:ℕ}(f:BP (d+1))(nz:f≠0):
    ∃l:ℕ,∃lead:BP d,lead≠0 ∧∀y:Vec d,MvPolynomial.eval y lead≠0→
    ∀ᶠz:ℂ×Vec d in 𝓝 (0,y),‖MvPolynomial.eval y lead‖/2*‖z.1‖^l≤‖MvPolynomial.eval (Fin.cons z.1 z.2) f‖:=by
  let Q:=MvPolynomial.finSuccEquiv ℂ d f
  have nn:Q≠0:=(MvPolynomial.finSuccEquiv ℂ d).map_ne_zero_iff.mpr nz
  obtain ⟨B,eq,nd⟩:=Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nn 0
  simp only [Polynomial.C_0,sub_zero] at eq nd
  have ln:B.coeff 0≠0:=fun z=>nd (X_dvd_iff.mpr z)
  refine ⟨Q.rootMultiplicity 0,B.coeff 0,ln,?_⟩
  intro y yn
  have value:height B (y,0)=MvPolynomial.eval y (B.coeff 0):=by simp [height,spec,←Polynomial.coeff_zero_eq_eval_zero]
  have co:ContinuousAt (fun z:ℂ×Vec d=>‖height B (z.2,z.1)‖) (0,y):=
    ((analytic_height B (y,0)).continuousAt.comp_of_eq ((continuous_snd (X:=ℂ) (Y:=Vec d)).prodMk continuous_fst).continuousAt (by rfl)).norm
  have pos:0<‖MvPolynomial.eval y (B.coeff 0)‖:=norm_pos_iff.mpr yn
  have near:=co.eventually (lt_mem_nhds (show ‖MvPolynomial.eval y (B.coeff 0)‖/2<‖height B (y,0)‖ by rw [value];linarith))
  filter_upwards [near] with z ht
  rw [←split_height f z.2 z.1];change _≤‖height Q (z.2,z.1)‖
  conv_rhs=>rw [eq]
  simp only [height,spec,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,norm_mul,norm_pow]
  rw [mul_comm];exact mul_le_mul_of_nonneg_left ht.le (pow_nonneg (norm_nonneg _) _)
theorem compact_zero_floor (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃U:Set (Vec 2),IsOpen U ∧ imagCenter v∈U ∧∀p:Polynomial (CoordRing (addClosure V)),p≠0→∃m:ℕ,∃f:BP 2,f≠0 ∧
    ∀K:Set (Vec 2),IsCompact K→K⊆U→(∀y∈K,MvPolynomial.eval y f≠0)→
      ∀ᶠt:ℂ in 𝓝[≠] 0,∀y∈K,‖t‖^m<‖clockRead (addClosure V) p t (restored w t y)‖:=by
  obtain ⟨O,oo,centerO,chosen⟩:=fixed_clock_witness sf w base v vi
  let pack(z:ℂ×Vec 2):Vec 3:=Fin.cons z.1 z.2
  have cont:Continuous pack:=by apply continuous_pi;intro i;cases i using Fin.cases with
                                                                               | zero=>exact continuous_fst
                                                                               | succ j=>exact (continuous_apply j).comp continuous_snd
  let U:Set (Vec 2):={x|pack (0,x)∈O}
  have cv:pack (0,imagCenter v)=center v:=by
    ext i;cases i using Fin.cases with
    | zero=>exact (boundaryInclusion_head ..).symm
    | succ j=>exact (boundaryInclusion_tail ..).symm
  refine ⟨U,oo.preimage (cont.comp (continuous_const.prodMk continuous_id)),by change pack (0,imagCenter v)∈O;rw [cv];exact centerO,?_⟩
  intro p pn
  obtain ⟨F,nF,h,⟨l,C,cp,bounds⟩,er⟩:=chosen p pn
  obtain ⟨k,f,nf,fl⟩:=joint_polynomial_floor F nF
  refine ⟨k+l+1,f,nf,?_⟩;intro K kc ku good
  let goal(t:ℂ)(y:Vec 2):Prop:=t≠0→‖t‖^(k+l+1)<‖clockRead _ p t (restored w t y)‖
  have joint(y:Vec 2)(ym:y∈K):∀ᶠz:ℂ×Vec 2 in 𝓝 (0,y),goal z.1 z.2:=by
    let c:=‖MvPolynomial.eval y f‖/2
    have cc:0<c:=half_pos (norm_pos_iff.mpr (good y ym))
    have sm:∀ᶠz:ℂ×Vec 2 in 𝓝 (0,y),‖z.1‖<min (c/C) 1:=continuous_fst.continuousAt.norm.eventually (gt_mem_nhds (by simpa using lt_min (div_pos cc cp) zero_lt_one))
    filter_upwards [cont.continuousAt.eventually (oo.mem_nhds (ku ym)),fl y (good y ym),sm] with z live low small
    intro tn
    have val:=er (pack z) live tn
    have upper:=bounds (pack z) live tn (lt_min_iff.mp small).2.le
    let a:=clockRead (addClosure V) p z.1 (restored w z.1 z.2)
    let b:=clockRead (addClosure V) h z.1 (restored w z.1 z.2)
    change c*‖z.1‖^k≤‖MvPolynomial.eval (pack z) F‖ at low
    change MvPolynomial.eval (pack z) F=a*b at val
    change ‖z.1‖^l*‖b‖≤C at upper
    rw [val,norm_mul] at low
    have tiny:C*‖z.1‖<c:=by simpa only [mul_comm] using (lt_div_iff₀ cp).mp (lt_min_iff.mp small).1
    have mult:c*‖z.1‖^(k+l)≤‖a‖*C:=calc
      _=(c*‖z.1‖^k)*‖z.1‖^l:=by rw [pow_add];ring
      _≤(‖a‖*‖b‖)*‖z.1‖^l:=by gcongr
      _≤‖a‖*C:=by rw [mul_assoc,mul_comm ‖b‖];gcongr
    apply (mul_lt_mul_iff_left₀ cp).mp
    calc ‖z.1‖^(k+l+1)*C=‖z.1‖^(k+l)*(C*‖z.1‖):=by rw [pow_succ];ring
         _<‖z.1‖^(k+l)*c:=mul_lt_mul_of_pos_left tiny (pow_pos (norm_pos_iff.mpr tn) _)
         _≤‖a‖*C:=by rwa [mul_comm _ c]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (kc.eventually_forall_of_forall_eventually joint),self_mem_nhdsWithin] with t run tn y ym
  exact run y ym tn
end EAC.ResultI.Weighted15.Block16
end
