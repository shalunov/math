module
public import WeightedFullBank16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial CompactlySupportedContinuousMap
open scoped Classical CompactlySupported ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan.ThreeData
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Positive-semidefinite matrix density of the actual singular current,
for all variable complex rows on a common conull set. Countably many
polarization tests of arbitrary rank are recorded, not just 2x2 minors. -/
theorem positive_realized (T:ThreeData n I J)(U:Ultrafilter ℕ)(late:(U:Filter ℕ)≤atTop):
    Nonempty (PositiveRealization T):=by
  obtain ⟨μ,fin,D,dm,non,dl,obs⟩:=T.all_bank U late
  let d:=fun s:TestLabel n=>D (.inl s)
  let M:=polarEntry d
  have loc:=fun s=>dl (.inl s)
  have val:∀s g,Tendsto (fun m=>T.diagVal m s g) U (𝓝 (∫x,d s x*g x ∂μ)):=fun s g=>obs (.inl s) g
  have ml:=polarEntry_local μ d loc
  have rep:=T.represents_wallCurrent U late μ d loc val
  have cl j (f:Vec n→ℂ) (fs:Smooth f)(fc:HasCompactSupport f):(∑i,∫x,dz i f x*M i j x ∂μ)=0:=by
    have h (i):=rep i j (dz i f) (dz_smooth i fs) (compact_dz i _ fc)
    simpa only [h] using wall_current_dz_closed T.prime T.upper T.π T.closed j f fs fc T.A T.B
  let R:MatrixRealization T:=⟨μ,fin,fun i=>d (.inl i),M,fun i=>non _,fun i=>dl _,ml,T.density_diagonal U μ d loc val,T.density_minor U μ d (fun i=>non _) loc val,rep,cl⟩
  refine ⟨⟨R,fun i=>dm _,?_,?_⟩⟩
  · intro i j
    have md (s:TestLabel n):Measurable (d s):=dm _
    change Measurable (polarEntry d i j)
    unfold polarEntry polarCode
    simp only [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.measurable.comp ((((md _).sub (md _)).sub (md _)).div_const _)).add ((Complex.continuous_ofReal.measurable.comp ((((md _).sub (md _)).sub (md _)).div_const _)).mul_const _)
  apply full_row_positivity;intro u v
  let z:=ratComplexRow u v
  let p:=linearPoly (allRow z)
  let w:=D (.inr (u,v))
  have realObs (m:ℕ)(g:C_c(Vec n,ℝ)):
      (((T.act m p p (realCC g)).re:ℝ):ℂ)=T.act m p p (realCC g):=by
    have eq:=mixed_real_conj T.prime T.upper T.π (fun _:Fin 1=>p) (fun _=>p) g g.continuous g.hasCompactSupport T.A T.B (width_pos m) (width_pos m)
    have h:=congrArg Complex.im eq
    change (conj (T.act m p p (realCC g))).im=(T.act m p p (realCC g)).im at h
    rw [Complex.conj_im] at h;apply Complex.ext <;>simp only [Complex.ofReal_re,Complex.ofReal_im] <;>linarith
  have eq:(fun x=>rowForm (fun i j=>M i j x) z z)=ᵐ[μ]fun x=>(w x:ℂ):=by
    apply ae_complex_of_cc μ (form_local16 μ M ml z) (locallyIntegrable_iff.mpr (fun H hc=>((dl (.inr (u,v))).integrableOn_isCompact hc).ofReal))
    intro g
    let Q:=fun i j=>∫x,realCC g x*M i j x ∂μ
    have l1:Tendsto (fun m=>rowForm (fun i j=>T.act m (X i) (X j) (realCC g)) z z) U (𝓝 (rowForm Q z z)):=
      tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun j _=>(T.real_test_limit U μ d loc val i j g).const_mul _
    have l2:=Complex.continuous_ofReal.continuousAt.tendsto.comp (obs (.inr (u,v)) g)
    have l3:Tendsto (fun m=>T.act m p p (realCC g)) U (𝓝 ((∫x,w x*g x ∂μ:ℝ):ℂ)):=l2.congr (fun m=>realObs m g)
    have same:rowForm Q z z=((∫x,w x*g x ∂μ:ℝ):ℂ):=tendsto_nhds_unique l1 (l3.congr (fun m=>T.all_form m z g))
    rw [show (∫x,(g x:ℂ)*rowForm (fun i j=>M i j x) z z ∂μ)=rowForm Q z z from form_eval16 μ M ml z _ (realCC_cont g) (realCC_compact g),same,←integral_complex_ofReal]
    apply integral_congr_ae;apply ae_of_all;intro x;push_cast;exact mul_comm ..
  filter_upwards [eq] with x hx
  change PositiveValue (rowForm (fun i j=>M i j x) z z)
  rw [hx];exact ⟨Complex.ofReal_im _,non _ _⟩
end EAC.ResultI.Weighted15.Fan.ThreeData
end
