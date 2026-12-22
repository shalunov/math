module
public import WeightedPolarObservation15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial CompactlySupportedContinuousMap
open scoped Classical ComplexConjugate CompactlySupported
namespace EAC.ResultI.Weighted15.Fan.ThreeData
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem source_complex_test (T:ThreeData n I J) (U:Ultrafilter ℕ) (μ:Measure (Vec n)) (D:TestLabel n→Vec n→ℝ)
    (dl:∀s,LocallyIntegrable (D s) μ) (val:∀s g,Tendsto (fun m=>T.diagVal m s g) U (𝓝 (∫x,D s x*g x ∂μ)))
    (i j:Fin n) (f:Vec n→ℂ) (fc:Continuous f) (fk:HasCompactSupport f):
    Tendsto (fun m=>T.act m (X i) (X j) f) U (𝓝 (∫x,f x*polarEntry D i j x ∂μ)):=by
  let r:C_c(Vec n,ℝ):=⟨⟨_,Complex.continuous_re.comp fc⟩,fk.comp_left Complex.zero_re⟩
  let s:C_c(Vec n,ℝ):=⟨⟨_,Complex.continuous_im.comp fc⟩,fk.comp_left Complex.zero_im⟩
  let h:=fun x=> -Complex.I*realCC s x
  have hc:Continuous h:=continuous_const.mul (realCC_cont s)
  have hk:HasCompactSupport h:=(realCC_compact s).mul_left
  have eq:f=fun x=>realCC r x-h x:=by
    funext x;change f x=(f x).re- -Complex.I*(f x).im
    rw [neg_mul,sub_neg_eq_add];simpa only [mul_comm] using (Complex.re_add_im (f x)).symm
  have split (m): T.act m (X i) (X j) f=T.act m (X i) (X j) (realCC r)-(-Complex.I)*T.act m (X i) (X j) (realCC s):=by
    unfold act;rw [eq,←compact_test_sub T.prime T.upper T.π _ _ (realCC r) h _ _ (realCC_cont r) hc (realCC_compact r) hk (wall_smooth ..) (wall_smooth ..)]
    rw [show h=(fun x=> -Complex.I*realCC s x) from rfl,leviAction_const_test]
  let M:=polarEntry D i j
  have ig (b:C_c(Vec n,ℝ)):Integrable (fun x=>realCC b x*M x) μ:=(polarEntry_local μ D dl i j).integrable_smul_left_of_hasCompactSupport (realCC_cont b) (realCC_compact b)
  have e:(∫x,f x*M x ∂μ)=(∫x,realCC r x*M x ∂μ)-(-Complex.I)*(∫x,realCC s x*M x ∂μ):=by
    rw [←integral_const_mul,←integral_sub (ig r) ((ig s).const_mul (-Complex.I))]
    apply integral_congr_ae;apply ae_of_all;intro x;dsimp only;rw [congrFun eq x];dsimp [h];ring
  rw [show (∫x,f x*polarEntry D i j x ∂μ)=_ from e]
  exact ((T.real_test_limit U μ D dl val i j r).sub ((T.real_test_limit U μ D dl val i j s).const_mul (-Complex.I))).congr fun m=>(split m).symm

theorem represents_wallCurrent (T:ThreeData n I J) (U:Ultrafilter ℕ) (late:(U:Filter ℕ)≤atTop) (μ:Measure (Vec n)) (D:TestLabel n→Vec n→ℝ)
    (dl:∀s,LocallyIntegrable (D s) μ) (val:∀s g,Tendsto (fun m=>T.diagVal m s g) U (𝓝 (∫x,D s x*g x ∂μ)))
    (i j:Fin n) (f:Vec n→ℂ) (fs:Smooth f) (fk:HasCompactSupport f):
    wallCurrent T.V T.π (fun _:Fin 1=>X i) (fun _=>X j) f T.A T.B=∫x,f x*polarEntry D i j x ∂μ:=by
  have h:=wall_current_limit T.V T.prime T.upper T.π T.closed (fun _:Fin 1=>X i) (fun _=>X j) f fs fk T.A T.B width width width_pos width_pos width_lim width_lim
  exact tendsto_nhds_unique (h.mono_left late) (T.source_complex_test U μ D dl val i j f fs.continuous fk)
end EAC.ResultI.Weighted15.Fan.ThreeData
end
