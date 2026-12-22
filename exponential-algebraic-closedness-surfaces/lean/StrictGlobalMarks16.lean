module
public import StrictGlobalAtlas16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
open scoped Classical
namespace EAC.ResultI.Toric16.FiniteAtlas
open StrictCone Normal14 Return14 Blow EAC.ResultI.Toric16.Cauchy
variable {n d:ℕ} {J:Type} [Fintype J] {W V:Set (Point n)} {R:Point n→Prop}

theorem flip_polys (s:Fin n→Bool) {f:Vec n→ℂ} (hf:Poly f) :
    ∃P D:BP n,∀v,Torus v→polyfn D v≠0 ∧ f (flip s v)*polyfn D v=polyfn P v:=by
  obtain ⟨A,B,hA,hB,h⟩:=flip_fraction s hf
  obtain ⟨P,p⟩:=as_polynomial hA
  obtain ⟨D,q⟩:=as_polynomial hB
  exact ⟨P,D,fun v tv=>by simpa only [Function.comp_apply,p,q,polyfn] using h v tv⟩

/-- Full-dimensional complex chart into the compact cube, with all globally
prescribed original affine marks as signed monomials times analytic units.
Statements hold on a genuinely larger ball than the compact covering core. -/
structure SignedChart (W:Set (Point n)) (f:J→Vec n→ℂ) (d:ℕ) where
  mask:Fin n→Bool
  g:Vec d→Vec n
  rad:ℝ
  positive:0<rad
  order:J→Row d
  unit:J→Vec d→ℂ
  analytic:∀t∈ball 0 (2*rad),AnalyticAt ℂ g t
  into:∀t∈ball 0 (2*rad),cubeChart mask (g t)∈compactify (Prod.snd '' W)
  genuine:∀t∈ball 0 (2*rad),Torus t→Torus (g t) ∧ flip mask (g t)∈Prod.snd '' W
  unit_at:∀j t,t∈ball 0 (2*rad)→AnalyticAt ℂ (unit j) t ∧ unit j t≠0
  mark:∀j t,t∈ball 0 (2*rad)→Torus t→f j (flip mask (g t))=unit j t*chi (order j) t

def SignedChart.draw {f:J→Vec n→ℂ} (c:SignedChart W f d):Vec d→(Fin n→Line):=cubeChart c.mask ∘ c.g

/-- Finite covering by actual equal-dimensional sheets in which any fixed list
of nonzero original global polynomial functions is simultaneously a Laurent
monomial times an analytic nonvanishing unit, even over infinity. The list
may include all torus coordinates, one common Noether base and discriminant. -/
theorem global_signed (fib:FiberModel V R W) (f:J→Vec n→ℂ) (hf:∀j,Poly (f j)) (live:∀j,∃x∈W,f j x.2≠0):
    ∃B:Finset (SignedChart W f (n-2)),compactify (Prod.snd '' W)⊆⋃c∈B,c.draw '' closedBall 0 c.rad:=by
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
  have setup (c:Sheet W M):∃h:SignedChart W f (n-2),h.mask=c.mask ∧ h.g=c.chart.g:=by
    let q:=c.chart.g
    have tor:∀ᶠt in 𝓝 (0:Vec (n-2)),Torus t→Torus (q t):=by
      have h(i:Fin n):∀ᶠt in 𝓝 (0:Vec (n-2)),Torus t→q t i≠0:=by
        simpa [q,M,polyfn,Function.comp_def] using mon_nonzero _ (c.chart.marks (.inl i))
      filter_upwards [Filter.eventually_all.mpr h] with t e ht i;exact e i ht
    choose a u au nu eq using fun j=>mon_div (c.chart.marks (.inr (.inl j))) (c.chart.marks (.inr (.inr j)))
    have near(j:J):∀ᶠt in 𝓝 (0:Vec (n-2)),(AnalyticAt ℂ (u j) t ∧ u j t≠0) ∧
        (Torus t→f j (flip c.mask (q t))=u j t*chi (a j) t):=by
      filter_upwards [(au j).eventually_analyticAt,(au j).continuousAt.eventually_ne (nu j),eq j,tor] with t at' ne e tr
      refine ⟨⟨at',ne⟩,fun ht=>?_⟩
      obtain ⟨nn,rr⟩:=rat c.mask j (q t) (tr ht)
      exact ((eq_div_iff nn).mpr rr).trans (e ht)
    obtain ⟨b,bp,bsub⟩:=Metric.mem_nhds_iff.mp (c.chart.analytic.eventually_analyticAt.and (c.chart.into.and (tor.and (Filter.eventually_all.mpr near))))
    let r:=b/3
    have rp:0<r:=by dsimp [r]; positivity
    have bs:ball (0:Vec (n-2)) (2*r)⊆ball 0 b:=ball_subset_ball (by dsimp [r];linarith)
    refine ⟨⟨c.mask,q,r,rp,a,u,fun t h=>(bsub (bs h)).1,?_,?_,fun j t h=>((bsub (bs h)).2.2.2 j).1,fun j t h=>((bsub (bs h)).2.2.2 j).2⟩,rfl,rfl⟩
    · intro t ht;change q t∈cubeChart c.mask ⁻¹' compactify (Prod.snd '' W);rw [affine_charts fib c.mask];exact (bsub (bs ht)).2.1
    intro t h ht
    have tr:=(bsub (bs h)).2.2.1 ht
    obtain ⟨v,hv,eq⟩:=(actual_trace fib c.mask tr).mp (bsub (bs h)).2.1
    exact ⟨tr,by rw [←eq,flip_twice];exact hv⟩
  choose prep mask same using setup
  let U(c:Sheet W M):Set (Vec (n-2)):=closedBall 0 (prep c).rad
  have ct(c:Sheet W M):ContinuousOn c.chart.g (U c):=by
    rw [←same c]
    intro x hx;apply ((prep c).analytic x _).continuousAt.continuousWithinAt
    exact closedBall_subset_ball (by linarith [(prep c).positive]) hx
  obtain ⟨T,cov⟩:=global_cover fib M active U (fun c=>closedBall_mem_nhds _ (prep c).positive) (fun _=>isCompact_closedBall _ _) ct
  refine ⟨T.image prep,fun x hx=>?_⟩
  obtain ⟨c,hc,t,ht,eq⟩:=mem_iUnion₂.mp (cov hx)
  exact mem_iUnion₂.mpr ⟨prep c,Finset.mem_image.mpr ⟨c,hc,rfl⟩,t,ht,by simpa [SignedChart.draw,Sheet.draw,mask,same] using eq⟩
end EAC.ResultI.Toric16.FiniteAtlas
end
