module
public import StrictIntrinsicTorus16
public import StrictRegularSheets16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
open scoped Classical
namespace EAC.ResultI.Toric16.General16
open StrictCone Normal14 Return14 Blow Toric16.Cauchy FiniteAtlas
variable {n d:ℕ} {J:Type} [Fintype J] {W V:Set (Point n)} {R:Point n→Prop}
open MeasureTheory Measure
structure LocalSheet (d:ℕ) (W:Set (Point n)) (M:(Fin n→Bool)→J→BP n) where
  mask:Fin n→Bool
  point:chartVar W mask
  chart:AffineChart (chartVar W mask) (M mask) d point.val
def LocalSheet.draw {M:(Fin n→Bool)→J→BP n} (y:LocalSheet d W M):Vec d→(Fin n→Line):=cubeChart y.mask ∘ y.chart.g

/-- Compact, equal-dimensional, jointly marked chart cover of the actual
W in the projective torus cube. Finitely many compact patches cover it
completely, and their radii may be chosen arbitrarily and independently
before the finite catalogue is selected. -/
theorem global_cover_gen (fib:Model W d) (M:(Fin n→Bool)→J→BP n)
    (live:∀s j,∃x∈chartVar W s,polyfn (M s j) x≠0)
    (U:LocalSheet d W M→Set (Vec d)) (nb:∀c,U c∈𝓝 0) (cmp:∀c,IsCompact (U c))
    (ct:∀c,ContinuousOn c.chart.g (U c)):
    ∃B:Finset (LocalSheet d W M),compactify (Prod.snd '' W)⊆⋃c∈B,c.draw '' U c:=by
  classical
  let C:=compactify (Prod.snd '' W)
  have regional (x:C):∃O:Set (Fin n→Line),IsOpen O ∧ x.val∈O ∧
      ∃T:Finset (LocalSheet d W M),O∩C⊆⋃c∈T,c.draw '' U c:=by
    let s:=fun i=>atInf (x.val i)
    let p:Vec n:=fun i=>affineValue (x.val i)
    have px:cubeChart s p=x.val:=chart_cover_point _
    have py:p∈chartVar W s:=(affine_charts_gen fib s) ▸ (show cubeChart s p∈C from px ▸ x.property)
    let mk (c:AffineChart (chartVar W s) (M s) d p):LocalSheet d W M:=⟨s,⟨p,py⟩,c⟩
    obtain ⟨w,hw⟩:=fib.irred.1
    have tr:flip s w.2∈locus W s:=⟨_,⟨w,hw,rfl⟩,rfl⟩
    obtain ⟨T,near⟩:=local_cover (chart_prime_gen fib s) (M s) ⟨_,to_hull tr,torus_locus fib.closed s tr⟩ (live s) (chart_degree_gen fib s) ⟨p,py⟩
      (U∘mk) (fun c=>nb (mk c)) (fun c=>cmp (mk c)) (fun c=>ct (mk c))
    obtain ⟨N,openN,sub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
    obtain ⟨O,os,op,po⟩:=_root_.mem_nhds_iff.mp openN
    refine ⟨cubeChart s '' O,(cube_open s).isOpenMap _ op,⟨p,po,px⟩,T.image mk,?_⟩
    rintro z ⟨⟨q,oq,rfl⟩,zc⟩
    have qy:q∈chartVar W s:=(affine_charts_gen fib s) ▸ zc
    obtain ⟨c,cm,⟨t,tu,h⟩⟩:=mem_iUnion₂.mp (sub ⟨os oq,qy⟩)
    exact mem_iUnion₂.mpr ⟨mk c,Finset.mem_image.mpr ⟨c,cm,rfl⟩,t,tu,congrArg (cubeChart s) h⟩
  choose O op has B cover using regional
  obtain ⟨T,sub⟩:=(compactify_compact (Prod.snd '' W)).elim_finite_subcover O op (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,has _⟩)
  refine ⟨T.biUnion B,fun x hx=>?_⟩
  obtain ⟨p,pm,inO⟩:=mem_iUnion₂.mp (sub hx)
  obtain ⟨c,cm,mem⟩:=mem_iUnion₂.mp (cover p ⟨inO,hx⟩)
  exact mem_iUnion₂.mpr ⟨c,Finset.mem_biUnion.mpr ⟨p,pm,cm⟩,mem⟩
theorem global_signed_shrink (fib:Model W d) (f:J→Vec n→ℂ) (hf:∀j,Poly (f j)) (live:∀j,∃x∈W,f j x.2≠0)
    (core:SignedChart W f d→Set (Vec d)) (nb:∀c,core c∈𝓝 0) (cmp:∀c,IsCompact (core c))
    (inside:∀c,core c⊆ball 0 (2*c.rad)):
    ∃B:Finset (SignedChart W f d),compactify (Prod.snd '' W)⊆⋃c∈B,c.draw '' core c:=by
  classical
  choose P D rat using fun (s:Fin n→Bool) (j:J)=>flip_polys s (hf j)
  let M (s:Fin n→Bool):Fin n⊕(J⊕J)→BP n:=Sum.elim X (Sum.elim (P s) (D s))
  have active(s i):∃x∈chartVar W s,polyfn (M s i) x≠0:=by
    rcases i with k|j
    · obtain ⟨v,hv⟩:=fib.irred.1
      have h:flip s v.2∈locus W s:=⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨_,to_hull h,by simpa [M,polyfn] using torus_locus fib.closed s h k⟩
    rcases j with j|j <;> obtain ⟨v,hv,nv⟩:=live j <;>
      have h:flip s v.2∈locus W s:=⟨_,⟨v,hv,rfl⟩,rfl⟩ <;>
      obtain ⟨nn,eq⟩:=rat s j _ (torus_locus fib.closed s h) <;>
      refine ⟨_,to_hull h,?_⟩
    · change polyfn (P s j) _≠0;rw [←eq,flip_twice];exact mul_ne_zero nv nn
    exact nn
  have setup (c:LocalSheet d W M):∃h:SignedChart W f d,h.mask=c.mask ∧ h.g=c.chart.g:=by
    let q:=c.chart.g
    have tor:∀ᶠt in 𝓝 (0:Vec d),Torus t→Torus (q t):=by
      have h(i:Fin n):∀ᶠt in 𝓝 (0:Vec d),Torus t→q t i≠0:=by
        simpa [q,M,polyfn,Function.comp_def] using mon_nonzero _ (c.chart.marks (.inl i))
      filter_upwards [Filter.eventually_all.mpr h] with t e ht i;exact e i ht
    choose a u au nu eq using fun j=>mon_div (c.chart.marks (.inr (.inl j))) (c.chart.marks (.inr (.inr j)))
    have near(j:J):∀ᶠt in 𝓝 (0:Vec d),(AnalyticAt ℂ (u j) t ∧ u j t≠0) ∧
        (Torus t→f j (flip c.mask (q t))=u j t*chi (a j) t):=by
      filter_upwards [(au j).eventually_analyticAt,(au j).continuousAt.eventually_ne (nu j),eq j,tor] with t at' ne e tr
      refine ⟨⟨at',ne⟩,fun ht=>?_⟩
      obtain ⟨nn,rr⟩:=rat c.mask j (q t) (tr ht)
      exact ((eq_div_iff nn).mpr rr).trans (e ht)
    obtain ⟨b,bp,bsub⟩:=Metric.mem_nhds_iff.mp (c.chart.analytic.eventually_analyticAt.and (c.chart.into.and (tor.and (Filter.eventually_all.mpr near))))
    let r:=b/3
    have rp:0<r:=by dsimp [r]; positivity
    have bs:ball (0:Vec d) (2*r)⊆ball 0 b:=ball_subset_ball (by dsimp [r];linarith)
    refine ⟨⟨c.mask,q,r,rp,a,u,fun t h=>(bsub (bs h)).1,?_,?_,fun j t h=>((bsub (bs h)).2.2.2 j).1,fun j t h=>((bsub (bs h)).2.2.2 j).2⟩,rfl,rfl⟩
    · intro t ht;change q t∈cubeChart c.mask ⁻¹' compactify (Prod.snd '' W);rw [affine_charts_gen fib c.mask];exact (bsub (bs ht)).2.1
    intro t h ht
    have tr:=(bsub (bs h)).2.2.1 ht
    obtain ⟨v,hv,eq⟩:=(actual_trace_gen fib c.mask tr).mp (bsub (bs h)).2.1
    exact ⟨tr,by rw [←eq,flip_twice];exact hv⟩
  choose prep mask same using setup
  let U(c:LocalSheet d W M):Set (Vec d):=core (prep c)
  have ct(c:LocalSheet d W M):ContinuousOn c.chart.g (U c):=by
    rw [←same c]
    intro x hx;exact ((prep c).analytic x (inside _ hx)).continuousAt.continuousWithinAt
  obtain ⟨T,cov⟩:=global_cover_gen fib M active U (fun c=>nb (prep c)) (fun c=>cmp (prep c)) ct
  refine ⟨T.image prep,fun x hx=>?_⟩
  obtain ⟨c,hc,t,ht,eq⟩:=mem_iUnion₂.mp (cov hx)
  exact mem_iUnion₂.mpr ⟨prep c,Finset.mem_image.mpr ⟨c,hc,rfl⟩,t,ht,by simpa [SignedChart.draw,LocalSheet.draw,mask,same] using eq⟩
theorem global_signed_gen (fib:Model W d) (f:J→Vec n→ℂ) (hf:∀j,Poly (f j)) (live:∀j,∃x∈W,f j x.2≠0):
    ∃B:Finset (SignedChart W f d),compactify (Prod.snd '' W)⊆⋃c∈B,c.draw '' closedBall 0 c.rad:=by
  apply global_signed_shrink fib f hf live (fun c=>closedBall 0 c.rad)
    (fun c=>closedBall_mem_nhds _ c.positive) (fun c=>isCompact_closedBall _ _)
  exact fun c=>closedBall_subset_ball (by linarith [c.positive])
theorem regular_lifts_gen {f:J→Vec n→ℂ} (fib:Model W d) (π:Vec n→Vec d) (ap:∀x,AnalyticAt ℂ π x)
    (B:Finset (SignedChart W f d))
    (cov:compactify (Prod.snd '' W)⊆⋃c∈B,c.draw '' closedBall 0 c.rad):
    ∀ᵐ y:Vec d,∀w∈W,π w.2=y→∃c∈B,∃t∈closedBall 0 c.rad,
        Torus t ∧ c.orig t=w.2 ∧ (fderiv ℂ (c.base π) t).det≠0:=by
  have each(c:{c//c∈B}):∀ᵐ y:Vec d,∀t∈closedBall 0 c.1.rad,Torus (c.1.g t)→c.1.base π t=y→
      Torus t ∧ (fderiv ℂ (c.1.base π) t).det≠0:=c.1.clean π ap
  filter_upwards [ae_all_iff.mpr each] with y clean w hw wy
  have tr:=fib.closed.1 _ hw
  obtain ⟨c,hc,t,ht,hit⟩:=mem_iUnion₂.mp (cov (subset_closure ⟨_,⟨w,hw,rfl⟩,rfl⟩))
  have raw:c.g t=flip c.mask w.2:=(cube_open c.mask).injective (hit.trans (cube_torus _ tr).symm)
  have eq:c.orig t=w.2:=by change flip c.mask (c.g t)=_;rw [raw,flip_twice]
  obtain ⟨t0,det⟩:=clean ⟨c,hc⟩ t ht (raw ▸ flip_torus _ tr) ((congrArg π eq).trans wy)
  exact ⟨c,hc,t,ht,t0,eq,det⟩
end EAC.ResultI.Toric16.General16
end
