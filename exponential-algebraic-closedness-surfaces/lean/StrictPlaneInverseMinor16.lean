module
public import StrictQuantifiedLevelGraph16
@[expose] public section
noncomputable section
open Set Filter Metric Topology
open scoped Classical
namespace EACJensen16.Raw16
open EAC EAC.ResultI
def axis2 (j:Fin 2):Vec 2:=Pi.single j 1
def other (j:Fin 2):Fin 2:=Fin.rev j
theorem axis_decompose (j:Fin 2)(z:Vec 2):z=z j • axis2 j + z (other j) • axis2 (other j):=by
  ext i;fin_cases j <;> fin_cases i <;> simp [axis2,other,Fin.rev,Pi.single_apply]
theorem axis_norm (j:Fin 2):‖axis2 j‖≤1:=by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro i
  by_cases e:j=i <;> simp [axis2,Pi.single_apply,e]
def freeFrame (j:Fin 2)(g:Vec 2→ℂ)(z:Vec 2):Vec 2:=![z (other j),g z]
def linearFrame (j:Fin 2)(L:Vec 2→L[ℂ]ℂ):Vec 2→L[ℂ]Vec 2:=
  ContinuousLinearMap.pi (fun i:Fin 2=>![ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) (other j),L] i)
theorem frame_regular {g:Vec 2→ℂ}{x:Vec 2}(j:Fin 2)(an:AnalyticAt ℂ g x):
    AnalyticAt ℂ (freeFrame j g) x ∧ fderiv ℂ (freeFrame j g) x=linearFrame j (fderiv ℂ g x):=by
  constructor
  · apply analyticAt_pi_iff.mpr;intro i;fin_cases i
    · exact (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) (other j)).analyticAt _
    · exact an
  · apply HasFDerivAt.fderiv
    apply hasFDerivAt_pi.mpr;intro i;fin_cases i
    · exact (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) (other j)).hasFDerivAt
    · exact an.differentiableAt.hasFDerivAt
theorem norm_inverse_frame (j:Fin 2)(L:Vec 2→L[ℂ]ℂ)(T:ℝ)(tp:1≤T)(bd:‖L‖≤T)
    (safe:T⁻¹≤‖L (axis2 j)‖):∃U:Vec 2≃L[ℂ]Vec 2,U.toContinuousLinearMap=linearFrame j L ∧ ‖U.symm.toContinuousLinearMap‖≤2*T^2:=by
  let M:=linearFrame j L
  have pos:0<T:=zero_lt_one.trans_le tp
  have eq(z:Vec 2):L z=z j*(L (axis2 j))+z (other j)*(L (axis2 (other j))):=by
    conv_lhs=>rw [axis_decompose j z,map_add,map_smul,map_smul];
    rfl
  have ax:‖L (axis2 (other j))‖≤T:=(L.le_opNorm_of_le (axis_norm _)).trans (by simpa using bd)
  have est(z:Vec 2):‖z‖≤(2*T^2)*‖M z‖:=by
    let v:=‖M z‖
    have fv:‖z (other j)‖≤v:=norm_le_pi_norm (M z) 0
    have hv:‖L z‖≤v:=norm_le_pi_norm (M z) 1
    have eq':z j*(L (axis2 j))=L z-z (other j)*(L (axis2 (other j))):=by rw [eq z];ring
    have le:‖z j‖*T⁻¹≤v+v*T:=calc
      _≤‖z j‖*‖L (axis2 j)‖:=by gcongr
      _=‖L z-z (other j)*(L (axis2 (other j)))‖:=by rw [←norm_mul,eq']
      _≤_:=by apply (norm_sub_le ..).trans;rw [norm_mul];exact add_le_add hv (mul_le_mul fv ax (norm_nonneg _) (norm_nonneg _))
    have zle:‖z j‖≤(v+v*T)*T:= (div_le_iff₀ pos).mp (by simpa only [div_eq_mul_inv] using le)
    have bound:‖z j‖≤2*T^2*v:=by nlinarith [mul_le_mul_of_nonneg_right tp (show 0≤v*T by dsimp [v];positivity)]
    have bound':‖z (other j)‖≤2*T^2*v:=fv.trans (by nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ)≤2*T^2 by nlinarith [sq_nonneg (T-1)]) (norm_nonneg (M z))])
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr;intro i
    have cases:i=j∨i=other j:=by fin_cases i <;> fin_cases j <;> decide
    exact cases.elim (fun e=>e ▸ bound) (fun e=>e ▸ bound')
  have inj:Function.Injective M:=by
    apply (injective_iff_map_eq_zero M).mpr;intro u z
    apply norm_eq_zero.mp;apply le_antisymm _ (norm_nonneg _);simpa [z] using est u
  let U:=ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f:=M.toLinearMap)).mp inj))
  refine ⟨U,rfl,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x;have e:M (U.symm x)=x:=U.apply_symm_apply x
  change ‖U.symm x‖≤_;simpa only [e] using est (U.symm x)
end EACJensen16.Raw16
end
