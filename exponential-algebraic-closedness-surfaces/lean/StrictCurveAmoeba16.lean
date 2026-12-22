module
public import StrictCurveProjection16
public import TropicalComplexCurve15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n:ℕ} {W:Set (Point n)}
theorem pair_cont (N:Space n):Continuous (pairing N):=by unfold pairing;fun_prop
theorem pair_smul (N:Space n) (t:ℝ) (v:Space n):pairing N (t • v)=t*pairing N v:=by
  simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring
def amoebaPlane (N:Space n) (p:Point n):ℝ:=pairing N (logvec p.2)
theorem amoeba_plane_ct (N:Space n) {p:Point n} (hp:Torus p.2):ContinuousAt (amoebaPlane N) p:=by
  apply (pair_cont N).continuousAt.comp
  apply continuousAt_pi.mpr;intro i
  exact (((continuous_apply i).comp continuous_snd).continuousAt.norm.log (norm_ne_zero_iff.mpr (hp i)))
theorem cross_values (fib:Model W 1) (N:Space n) (live:∃w∈Trop W,pairing N w≠0) (r:ℝ):
    (∃x∈W,amoebaPlane N x<r) ∧ (∃y∈W,r<amoebaPlane N y):=by
  obtain ⟨⟨u,tu,neg⟩,v,tv,pos⟩:=scalar_tropical_onto fib N live
  constructor
  · obtain ⟨p,pW,b,bp,bz,lim⟩:=realized_dir fib u tu
    have comp: Tendsto (fun j=>b j*amoebaPlane N (p j)) atTop (𝓝 (pairing N u)):=by
      simpa only [Function.comp_def,pair_smul,amoebaPlane] using (pair_cont N).continuousAt.tendsto.comp lim
    have zero:Tendsto (fun j=>b j*r) atTop (𝓝 0):=by simpa using bz.mul_const r
    obtain ⟨j,hj⟩:=(comp.eventually_lt zero neg).exists
    exact ⟨_,pW j,lt_of_mul_lt_mul_left hj (bp j).le⟩
  · obtain ⟨p,pW,b,bp,bz,lim⟩:=realized_dir fib v tv
    have comp: Tendsto (fun j=>b j*amoebaPlane N (p j)) atTop (𝓝 (pairing N v)):=by
      simpa only [Function.comp_def,pair_smul,amoebaPlane] using (pair_cont N).continuousAt.tendsto.comp lim
    have zero:Tendsto (fun j=>b j*r) atTop (𝓝 0):=by simpa using bz.mul_const r
    obtain ⟨j,hj⟩:=(zero.eventually_lt comp pos).exists
    exact ⟨_,pW j,lt_of_mul_lt_mul_left hj (bp j).le⟩

/-- Every nonconstant real logarithmic functional on the genuine
tropicalization of a toric complex curve takes every real value on EACH
nonempty algebraic principal open of the curve, including at zero.
The real row need not be proportional to a rational character. -/
theorem curve_amoeba_surjective (fib:Model W 1) (N:Space n) (live:∃w∈Trop W,pairing N w≠0)
    (Q:MvPolynomial (Coord n) ℂ) (good:∃q∈W,eval (coords q) Q≠0) (r:ℝ):
    ∃q∈W,eval (coords q) Q≠0∧amoebaPlane N q=r:=by
  let Z:Set (Point n):={p∈W|eval (coords p) Q≠0}
  have dim:Algebra.trdeg ℂ (RegularRing W)=1:=by
    simpa using dimension_of_coordinates fib.closed fib.irred ((coords_fixed fib.fixed).mpr fib.codim.1)
      (fun h=>fib.codim.2 ((coords_fixed fib.fixed).mp h))
  have con:IsConnected Z:=Curve15.affine_curve_open fib.closed fib.irred dim Q good
  obtain ⟨⟨a,ha,la⟩,b,hb,lb⟩:=cross_values fib N live r
  have fr(q)(hq:q∈W):∃ᶠp in 𝓝[W] q,p∈Z:=by
    apply ((principal_frequent fib.closed fib.irred (poly_eval Q) good hq).and_eventually self_mem_nhdsWithin).mono
    exact fun _ e=>⟨e.2,e.1⟩
  have fa:∀ᶠp in 𝓝[W] a,amoebaPlane N p<r:=(amoeba_plane_ct N (fib.closed.1 _ ha)).continuousWithinAt.tendsto.eventually_lt_const la
  have fb:∀ᶠp in 𝓝[W] b,r<amoebaPlane N p:=(amoeba_plane_ct N (fib.closed.1 _ hb)).continuousWithinAt.tendsto.eventually_const_lt lb
  obtain ⟨a',ma,a0⟩:=((fr a ha).and_eventually fa).exists
  obtain ⟨b',mb,b0⟩:=((fr b hb).and_eventually fb).exists
  obtain ⟨u,mu,eq⟩:=con.2.intermediate_value ma mb (fun p (hp:p∈Z)=>(amoeba_plane_ct N (fib.closed.1 _ hp.1)).continuousWithinAt) (show r∈Icc (amoebaPlane N a') (amoebaPlane N b') from ⟨a0.le,b0.le⟩)
  exact ⟨u,mu.1,mu.2,eq⟩
end EAC.ResultI.Phase15
end
