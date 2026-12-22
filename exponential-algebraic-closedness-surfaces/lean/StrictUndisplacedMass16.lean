module
public import StrictOccupiedFlatContact16
public import StrictOrdinaryTargetArea16
public import StrictCompactContactStrip16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory MvPolynomial
open scoped Classical Function ENNReal
namespace EAC.ResultI.StrictCone.Ordinary16
open Weighted15 Freeze15
variable {n:ℕ}{X:Set (Vec n)}

theorem rows_strip_bound (A:Rows 2 n)(x:Vec n){w:WeightCone n}(ker:w∈(realRows A).ker):
    ∀i,|(addMap A x i).re|≤‖(realRows A).toContinuousLinearMap‖*dist (realVector x) w:=by
  intro i;let D:=(realRows A).toContinuousLinearMap
  have e:(D (realVector x-w)) i=(addMap A x i).re:=by
    change (realRows A (realVector x-w)) i=_
    rw [map_sub,show realRows A w=0 from ker,sub_zero,row_re_add];rfl
  rw [←e,←Real.norm_eq_abs];exact (norm_le_pi_norm _ i).trans (by simpa only [dist_eq_norm] using D.le_opNorm (realVector x-w))

/-- The normalized (ε⁻²) undisplaced top Jacobian on a compact part
of an actual algebraic surface vanishes on the ε-neighborhood of any
closed incident cell whose physical imaginary base is null. The bound
is simultaneous over all honest disjoint holomorphic chart partitions. -/
theorem vanishing_strip (pr:ClosedPrime X)(dim:¬AtLeast X id 3)
    (A:Rows 2 n)(S:Set (WeightCone n))(sc:IsClosed S)(plane:S⊆(realRows A).ker)
    (null:volume (closure {v|∃x∈X,addMap A x=imaginaryBase v ∧ realVector x∈S})=0)
    (K:Set (Vec n))(kc:IsCompact K)(kx:K⊆X):
    ∀δ:ℝ,0<δ→∀ᶠε:ℝ in 𝓝[>] 0,∀{I:Type} [Countable I] (Ω s:I→Set (Vec 2)) (χ:I→Vec 2→Vec n),
      (∀i,IsOpen (Ω i))→(∀i,MeasurableSet (s i))→(∀i,s i⊆Ω i)→
      (∀i,ContDiffOn ℂ 1 (χ i) (Ω i))→(∀i,InjOn (χ i) (s i))→(∀i,MapsTo (χ i) (s i) K)→
      Pairwise (Disjoint on (fun i=>χ i '' s i))→
      (∀i v,v∈s i→∃w∈S,dist (realVector (χ i v)) w<ε)→
      (∑'i,∫⁻v in s i,detDensity (addMap A∘χ i) v^2)≤ ENNReal.ofReal (δ*ε^2):=by
  classical
  let p:=fun i=>rowPolynomial (A i)
  obtain ⟨D,generic⟩:=algebraic_target_atlas X pr dim p
  let M:=‖(realRows A).toContinuousLinearMap‖
  have mp:0≤M:=norm_nonneg _
  let c:ℝ:=(D:ℝ)*(2*M)^2
  have cp:0≤c:=by dsimp [c];positivity
  intro δ dp
  let η:=δ/(c+1)
  have ep:0<η:=div_pos dp (by positivity)
  let P:=closure {v|∃x∈X,addMap A x=imaginaryBase v ∧ realVector x∈S}
  obtain ⟨O,sub,op,small⟩:=P.exists_isOpen_lt_of_lt (μ:=volume) (ENNReal.ofReal η) (null ▸ ENNReal.ofReal_pos.mpr ep)
  obtain ⟨a,ap,near⟩:=compact_incidence_near A sc plane K kc kx O op (fun _ h=>sub (subset_closure h))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ap),self_mem_nhdsWithin] with ε (ea:ε<a) (e0:0<ε)
  intro I ct Ω s χ os ms ss sm inj maps sep clos
  let F:=fun i=>addMap A ∘ χ i
  have fb:∀i,MapsTo (F i) (s i) (baseStrip 2 (M*ε) O):=by
    intro i v vs;obtain ⟨w,ws,lt⟩:=clos i v vs
    apply (strip_read ..).mpr
    exact ⟨fun j=>(rows_strip_bound A (χ i v) (plane ws) j).trans (mul_le_mul_of_nonneg_left lt.le mp),near _ (maps i vs) w ws (lt.trans ea)⟩
  have eq (i): (fun z j=>eval (χ i z) (p j))=F i:=by funext z j;exact eval_row _ _
  have est:=generic Ω s χ os ms ss (fun i=>(sm i).restrict_scalars ℝ) inj (fun i v vs=>kx (maps i vs)) sep _ (strip_meas _ op.measurableSet) (fun i=>eq i ▸ fb i)
  simp_rw [eq,strip_volume] at est
  have same (i) (z) (h:z∈s i):detDensity (F i) z^2=ENNReal.ofReal |(fderiv ℝ (F i) z).det|:=by
    have hol:ContDiffOn ℂ 1 (F i) (Ω i):=by rw [←eq];exact contDiffOn_pi.mpr (fun j=>holomorphic_projection_smooth (sm i) (p j))
    change (ENNReal.ofReal ‖(fderiv ℂ (F i) z).det‖)^2=_
    rw [complex_jacobian_sq _ ((hol.contDiffAt ((os i).mem_nhds (ss i h))).differentiableAt one_ne_zero),ENNReal.ofReal_pow (norm_nonneg _)]
  have cost:c*η≤δ:=by change c*(δ/(c+1))≤δ;rw [←mul_div_assoc];apply (div_le_iff₀ (by positivity)).mpr;nlinarith
  calc (∑'i,∫⁻z in s i,detDensity (F i) z^2)=_:=tsum_congr (fun i=>setLIntegral_congr_fun (ms i) (same i))
       _ ≤ _:=est
       _ ≤ (D:ℝ≥0∞)*((ENNReal.ofReal (2*(M*ε)))^2*ENNReal.ofReal η):=by gcongr
       _ = ENNReal.ofReal ((c*η)*ε^2):=by
         rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
         congr 1;unfold c;ring
       _ ≤ _:=ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right cost (sq_nonneg _))
end EAC.ResultI.StrictCone.Ordinary16
end
