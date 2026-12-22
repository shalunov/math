module
public import OrdinarySliceArea16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Ordinary16 Toric16.General16 Normal14 Weighted15 Density
variable {n d:ℕ} {W:Set (Point (d+2))} {X:Set (Vec (d+2))}
theorem compact_slab {S:Set (Vec n)}{A:Rows 2 n}{O:Set (Vec 2)}{s:Vec 2→Vec n}(br:BranchOver S A O s)
    (v:WeightCone n)(a:WeightCone 2){r:ℝ}(rp:0<r)
    (guard:∀y∈ball (imaginaryBase a) r,∀t∈ball (1:ℂ) r,t.re≠0 ∧ shiftBase A v y t∈O ∧ chartAt A s v y t≠0):
    ∃K:Set (Vec (n+1)),IsCompact K ∧ (∀z∈K,tailVec z∈S ∧ tailVec z≠0 ∧ (z 0).re≠0) ∧
    ∀y∈closedBall (imaginaryBase a) (r/2),∀t∈closedBall (1:ℂ) (r/2),timePair t (chartAt A s v y t)∈K:=by
  let Y:=closedBall (imaginaryBase a) (r/2)
  let T:=closedBall (1:ℂ) (r/2)
  let P:=Y ×ˢ T
  let g:=fun z:Vec 2 × ℂ=>timePair z.2 (chartAt A s v z.1 z.2)
  have sub{z:Vec 2 × ℂ}(zp:z∈P):z.1∈ball (imaginaryBase a) r ∧ z.2∈ball (1:ℂ) r:=
    ⟨closedBall_subset_ball (by linarith) zp.1,closedBall_subset_ball (by linarith) zp.2⟩
  have ch:(∀z∈P,ContinuousAt g z):=by
    intro z hz;have h:=guard z.1 (sub hz).1 z.2 (sub hz).2
    have cb:Continuous (fun z:Vec 2 × ℂ=>shiftBase A v z.1 z.2):=continuous_fst.sub (continuous_snd.smul continuous_const)
    have cs:ContinuousAt (fun z:Vec 2 × ℂ=>chartAt A s v z.1 z.2) z:=by
      change ContinuousAt (s∘(fun z:Vec 2 × ℂ=>shiftBase A v z.1 z.2)) z
      exact ((br _ h.2.1).1.continuousAt).comp (f:=fun a:Vec 2 × ℂ=>shiftBase A v a.1 a.2) (x:=z) cb.continuousAt
    apply continuousAt_pi.mpr;intro i;refine Fin.cases (continuous_snd.continuousAt) (fun l=>?_) i
    exact (continuous_apply l).continuousAt.comp cs
  refine ⟨g '' P,((isCompact_closedBall ..).prod (isCompact_closedBall ..)).image_of_continuousOn (fun z hz=>(ch z hz).continuousWithinAt),?_,fun y hy t ht=>⟨(y,t),⟨hy,ht⟩,rfl⟩⟩
  rintro _ ⟨z,hz,rfl⟩;have h:=guard z.1 (sub hz).1 z.2 (sub hz).2;exact ⟨(br _ h.2.1).2.1,h.2.2,h.1⟩
/-- Positive lower bound for the genuine algebraic trace over the good
displaced time disc on a single compact set away from both exceptional
faces. The bound and compact set are independent of the smoothing radius. -/
theorem Catalogue.displaced_energy {L:Layout W d}(C:Catalogue L)(m:Model W d)(ih:Fin d)
    (hx:ClosedPrime X)(dim:¬AtLeast X id 3)(gd:GoodDirection W X)(D:Set (WeightCone (d+2)))(den:Dense D):
    ∃(A:Rows 2 (d+2))(i:Occupied C.occ),Indep A ∧ Dominant X (addMap A) ∧ i.val.2.val.range=(realRows A).ker ∧
    ∃v∈D,∃K:Set (Vec ((d+2)+1)),IsCompact K ∧ (∀z∈K,tailVec z∈X ∧ tailVec z≠0 ∧ (z 0).re≠0) ∧
    ∃r:ℝ,0<r ∧ ∃c:ℝ≥0∞,0<c ∧ ∀ᶠε:ℝ in 𝓝[>]0,∀t∈ball (1:ℂ) r,
    c≤∫⁻u,sliceTrace X A v K (fun z=>ENNReal.ofReal (C.coefficient i (commonQ C A i) ε z)) t u:=by
  obtain ⟨A,O,s,hi,dom,oo,br,i,plane,v,vd,a,r,h,b,rp,hp,bp,guard,low⟩:=C.displaced_lower_full m ih hx dim gd D den
  obtain ⟨K,kc,kex,cover⟩:=compact_slab br v a rp guard
  let Y:=ball a (r/4)
  let c:=ENNReal.ofReal (b*(2*h)^2)*volume Y
  have cp:0<c:=ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (measure_ball_pos volume a (by linarith:0<r/4)).ne'
  refine ⟨A,i,hi,dom,plane,v,vd,K,kc,kex,r/2,by linarith,c,cp,?_⟩
  have t0:Tendsto (fun ε:ℝ=>h*ε) (𝓝[>]0) (𝓝 0):=by
    simpa using (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id):Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (h*0)))
  filter_upwards [low,t0.eventually_lt_const (by linarith:0<(r/2)/2),self_mem_nhdsWithin] with ε lower w (e0:0<ε)
  intro t ht
  let U:=baseStrip 2 (h*ε) Y
  have sub{y}(hy:y∈U):y∈baseStrip 2 (h*ε) (ball a (r/2)):=⟨hy.1,ball_subset_ball (by linarith) hy.2⟩
  have yb{y}(hy:y∈U):y∈ball (imaginaryBase a) (r/2):=by
    apply thin_in_ball a (half_pos rp) w
    have eq:r/2/2=r/4:=by ring
    rw [eq];exact hy
  have le:=slice_area_lower A v K (fun z=>ENNReal.ofReal (C.coefficient i (commonQ C A i) ε z)) t (frame_ae_rows X hx dim A dom) s U (strip_meas _ measurableSet_ball) (ENNReal.ofReal (b/ε^2)) (fun y hy=>by
    have ⟨_,inO,_,_,bd⟩:=lower y (sub hy) t (ball_subset_ball (by linarith) ht)
    exact ⟨(br _ inO).2.1,(br _ inO).2.2.1,cover y (ball_subset_closedBall (yb hy)) t (ball_subset_closedBall ht), ENNReal.ofReal_le_ofReal bd⟩)
  apply le_trans _ le
  rw [show U=baseStrip 2 (h*ε) Y from rfl,strip_volume,←mul_assoc,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
  have eq:b/ε^2*(2*(h*ε))^2=b*(2*h)^2:=by field_simp <;> ring
  rw [eq]
end EAC.ResultI.StrictCone.Newton16
end
