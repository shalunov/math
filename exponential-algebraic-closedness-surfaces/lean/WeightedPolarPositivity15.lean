module
public import WeightedPolarObservation15
public import WeightedDensityEquality15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial CompactlySupportedContinuousMap
open scoped Classical ComplexConjugate CompactlySupported
namespace EAC.ResultI.Weighted15.Fan.ThreeData
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem density_quad (T:ThreeData n I J) (U:Ultrafilter ℕ) (μ:Measure (Vec n)) (D:TestLabel n→Vec n→ℝ)
    (dl:∀s,LocallyIntegrable (D s) μ) (val:∀s g,Tendsto (fun m=>T.diagVal m s g) U (𝓝 (∫x,D s x*g x ∂μ)))
    (i j:Fin n) (u v:ℚ):
    D (pairLabel i j u v)=ᵐ[μ]fun x=>quadReal (D (.inl i) x) (D (.inl j) x) (polarEntry D i j x) (u:ℝ) (v:ℝ):=by
  let a:=D (.inl i);let b:=D (.inl j);let z:=polarEntry D i j
  have la:=dl (.inl i);have lb:=dl (.inl j);have lz:=polarEntry_local μ D dl i j
  apply ae_real_of_cc μ (dl _)
  · apply locallyIntegrable_iff.mpr;intro K ck
    exact (quadReal_integral (μ.restrict K) a b z (u:ℝ) (v:ℝ) (la.integrableOn_isCompact ck) (lb.integrableOn_isCompact ck) (lz.integrableOn_isCompact ck)).1
  intro g
  let w:=fun s x=>g x*D s x;let Z:=fun x=>(g x:ℂ)*z x
  have wi (s):Integrable (w s) μ:=(dl s).integrable_smul_left_of_hasCompactSupport g.continuous g.hasCompactSupport
  have zi:Integrable Z μ:=lz.integrable_smul_left_of_hasCompactSupport (Complex.continuous_ofReal.comp g.continuous) (g.hasCompactSupport.comp_left Complex.ofReal_zero)
  have eq (s):(∫x,D s x*g x ∂μ)=∫x,w s x ∂μ:=by apply integral_congr_ae;exact ae_of_all _ fun x=>mul_comm ..
  have h:=quadReal_lim (val (.inl i) g) (val (.inl j) g) (T.real_test_limit U μ D dl val i j g) (u:ℝ) (v:ℝ)
  have same:=tendsto_nhds_unique (val (pairLabel i j u v) g) (h.congr fun m=>(T.pair_diag m i j u v g).symm)
  simp only [eq] at same
  have Q: (∫x,w (pairLabel i j u v) x ∂μ)=quadReal (∫x,w (.inl i) x ∂μ) (∫x,w (.inl j) x ∂μ) (∫x,Z x ∂μ) (u:ℝ) (v:ℝ):=same
  change (∫x,w (pairLabel i j u v) x ∂μ)=_
  rw [Q,←(quadReal_integral μ _ _ Z (u:ℝ) (v:ℝ) (wi (.inl i)) (wi (.inl j)) zi).2]
  apply integral_congr_ae;apply ae_of_all;intro x;exact quadReal_scale ..

theorem density_minor (T:ThreeData n I J) (U:Ultrafilter ℕ) (μ:Measure (Vec n)) (D:TestLabel n→Vec n→ℝ)
    (dp:∀s x,0≤D s x) (dl:∀s,LocallyIntegrable (D s) μ) (val:∀s g,Tendsto (fun m=>T.diagVal m s g) U (𝓝 (∫x,D s x*g x ∂μ)))
    (i j:Fin n):∀ᵐ x ∂μ,‖polarEntry D i j x‖^2≤D (.inl i) x*D (.inl j) x:=by
  have all:∀ᵐ x ∂μ,∀u v:ℚ,D (pairLabel i j u v) x=quadReal (D (.inl i) x) (D (.inl j) x) (polarEntry D i j x) (u:ℝ) (v:ℝ):=
    ae_all_iff.mpr fun u=>ae_all_iff.mpr fun v=>T.density_quad U μ D dl val i j u v
  filter_upwards [all] with x hx
  apply minor_of_rat_quadratic _ _ _ (dp _ x)
  intro u v;change 0≤quadReal _ _ _ _ _;rw [←hx u v];exact dp _ _

theorem density_diagonal (T:ThreeData n I J) (U:Ultrafilter ℕ) (μ:Measure (Vec n)) (D:TestLabel n→Vec n→ℝ)
    (dl:∀s,LocallyIntegrable (D s) μ) (val:∀s g,Tendsto (fun m=>T.diagVal m s g) U (𝓝 (∫x,D s x*g x ∂μ)))
    (i:Fin n):∀ᵐ x ∂μ,polarEntry D i i x=(D (.inl i) x:ℂ):=by
  apply ae_complex_of_cc μ (polarEntry_local μ D dl i i)
  · apply locallyIntegrable_iff.mpr;intro K ck;exact ((dl (.inl i)).integrableOn_isCompact ck).ofReal
  intro g;rw [T.diagonal_is_actual U μ D dl val i g,←integral_complex_ofReal]
  apply integral_congr_ae;apply ae_of_all;intro x;push_cast;ring
end EAC.ResultI.Weighted15.Fan.ThreeData
end
