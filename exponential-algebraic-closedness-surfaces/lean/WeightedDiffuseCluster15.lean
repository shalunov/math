module
public import WeightedVagueCut15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal CompactlySupported
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The full two-Newton-wall product on the irreducible affine surface has an
actual Radon cluster point giving zero mass to EVERY proper algebraic cut.
The same measure and subsequence filter work for all polynomials. -/
theorem mixed_diffuse_cluster {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (π:Vec n→Vec 2) (B:TraceBank S π) (A:I→Vec n→L[ℂ]ℂ) (C:J→Vec n→L[ℂ]ℂ)
    (U:Ultrafilter ℕ) (late:(U:Filter ℕ)≤atTop) (ε:ℕ→ℝ) (ep:∀t,0<ε t) (el:Tendsto ε atTop (𝓝 0)):
    ∃ν:Measure (Vec n),ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      (∀g:C_c(Vec n,ℝ),Tendsto (fun t=>∫x,g x ∂B.graphMeasure (chartMixed A C (ε t) (ε t))) U (𝓝 (∫x,g x ∂ν))) ∧
      ∀f:MvPolynomial (Fin n) ℂ,(∃x∈S,eval x f≠0)→ν {x|eval x f=0}=0:=by
  let μ:=fun t=>B.graphMeasure (chartMixed A C (ε t) (ε t))
  letI inst (t:ℕ):IsFiniteMeasureOnCompacts (μ t):=⟨fun {K} kc=>by
    obtain ⟨M,mf,b⟩:=mixed_mass_finite S pr up A C K kc
    rw [show μ t=B.graphMeasure (chartMixed A C (ε t) (ε t)) from rfl,B.graphMeasure_apply _ K kc.isClosed.measurableSet]
    exact (b π B _ _ (ep t) (ep t)).trans_lt mf.lt_top⟩
  obtain ⟨ν,reg,fin,lim⟩:=mixed_vague_cluster pr up π B A C U ε ε ep ep
  letI:=fin
  refine ⟨ν,reg,fin,lim,fun f nf=>?_⟩
  let F:=fun x:Vec n=>‖eval x f‖
  have cf:Continuous F:=f.continuous_eval.norm
  have van (K:Set (Vec n)) (kc:IsCompact K) (m:ℕ→ℕ) (ml:Tendsto m atTop atTop):
      Tendsto (fun j=>μ (m j) (K ∩ {x|F x≤1/((j:ℝ)+1)})) atTop (𝓝 0):=by
    have h:=mixed_cut_zero S pr up π B A C K kc f nf (ε ∘ m) (fun j=>1/((j:ℝ)+1)) (fun j=>ep _) (el.comp ml) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [μ,B.graphMeasure_apply _ _ (kc.isClosed.measurableSet.inter (isClosed_le cf continuous_const).measurableSet),Function.comp_apply,F] using h
  let Z: Set (Vec n):={x|eval x f=0}
  have zc:IsClosed Z:=isClosed_eq f.continuous_eval continuous_const
  let K:=fun j:ℕ=>Z∩Metric.closedBall 0 (j:ℝ)
  have cover:Z=⋃j,K j:=by
    ext x;constructor
    · intro xz;obtain ⟨j,hj⟩:=exists_nat_ge ‖x‖
      exact mem_iUnion.mpr ⟨j,xz,by simpa using hj⟩
    · intro hx;obtain ⟨j,hj⟩:=mem_iUnion.mp hx;exact hj.1
  change ν Z=0;rw [cover]
  apply measure_iUnion_null;intro j
  apply vague_zero_compact U late μ ν lim F cf van (K j) ((isCompact_closedBall _ _).inter_left zc)
  intro x hx;simp [F,(show eval x f=0 from hx.1)]
end EAC.ResultI.Weighted15.Fan
end
