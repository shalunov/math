module
public import StrictChartDegree16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
open scoped Classical
namespace EAC.ResultI.Toric16.FiniteAtlas
open StrictCone Normal14 Return14 Blow EAC.ResultI.Toric16.Cauchy
variable {n d:ℕ} {J:Type} [Fintype J]

theorem dense_test {Y:Set (Vec n)} (pr:ClosedPrime Y) (D:BP n) (live:∃v∈Y,polyfn D v≠0):
    Y⊆closure {y∈Y|polyfn D y≠0}:=by
  letI : (coordIdeal Y).IsPrime:=coordPrime Y pr
  let q:=Ideal.Quotient.mk (coordIdeal Y)
  have ne:q D≠0:=by intro eq;obtain ⟨v,hv,nv⟩:=live;exact nv ((Ideal.Quotient.eq_zero_iff_mem.mp eq) v hv)
  intro x hx
  obtain ⟨ω,nz,lim⟩:=affine_dense (atPoint Y x hx) (q D) ne
  let v (k:ℕ) (i:Fin n):=ω k (variableAt Y i)
  have inside (k):v k∈{y∈Y|polyfn D y≠0}:=⟨coord_place_actual _ pr _,(eval_place (ω k) D).symm.trans_ne (nz k)⟩
  apply mem_closure_of_tendsto (f:=v) (b:=(Ultrafilter.of (atTop:Filter ℕ):Filter ℕ)) _ (Eventually.of_forall inside)
  exact tendsto_pi_nhds.mpr fun i=>atPoint_var Y x hx i ▸ lim (variableAt Y i)

theorem close_subcover {Z:Type} [TopologicalSpace Z] {A B C:Set Z} {p:Z}
    (den:A⊆closure B) (co:IsClosed C) (cov:C∈𝓝[B]p):C∈𝓝[A]p:=by
  obtain ⟨U,ou,sub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp cov
  obtain ⟨O,ob,op,po⟩:=mem_nhds_iff.mp ou
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨O,op.mem_nhds po,fun z ⟨oz,az⟩=>?_⟩
  letI:NeBot (𝓝[B] z):=mem_closure_iff_nhdsWithin_neBot.mp (den az)
  apply co.mem_of_tendsto (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=B) (a:=z)))
  filter_upwards [self_mem_nhdsWithin (s:=B),mem_nhdsWithin_of_mem_nhds (op.mem_nhds oz)] with v vb vo
  exact sub ⟨ob vo,vb⟩

/-- Near every point of the actual algebraic variety (also singular/excluded
points), finitely many jointly marked d-dimensional charts cover the WHOLE
variety, not just its generic open. The source patches can be shrunk
independently to arbitrary compact neighborhoods inside analytic charts. -/
theorem local_cover {Y:Set (Vec n)} (pr:ClosedPrime Y) (M:J→BP n)
    (pos:∃v∈Y,Torus v) (live:∀j,∃v∈Y,polyfn (M j) v≠0)
    (deg:Algebra.trdeg ℂ (CoordRing Y)=d) (p:Y)
    (U:AffineChart Y M d p.1→Set (Vec d)) (nb:∀c,U c∈𝓝 0) (cmp:∀c,IsCompact (U c))
    (ct:∀c,ContinuousOn c.g (U c)):
    ∃T:Finset (AffineChart Y M d p.1),(⋃c∈T,c.g '' U c)∈𝓝[Y]p.1:=by
  classical
  obtain ⟨D,dn,go⟩:=normalized_atlas pr M pos live deg
  let A:={y∈Y|polyfn D y≠0}
  have den:Y⊆closure A:=dense_test pr D dn
  have cov:∃T:Finset (AffineChart Y M d p.1),(⋃c∈T,c.g '' U c)∈𝓝[A]p.1:=by
    apply finite_neighborhood_bank;intro F f
    let v (y:Vec n):Y:=if hy:y∈Y then ⟨y,hy⟩ else p
    have near:∀ᶠy in F,y∈A:=f self_mem_nhdsWithin
    have fix:∀ᶠy in F,(v y).val=y:=near.mono (fun y h=>by simp [v,h.1])
    have vp:Tendsto (fun y=>(v y).val) F (𝓝 p.val):=(show Tendsto id F (𝓝 p.val) from f.trans nhdsWithin_le_nhds).congr' (fix.mono (fun y e=>e.symm))
    have act:∀ᶠy in F,polyfn D (v y).val≠0:=by filter_upwards [fix,near] with y eq h;rw [eq];exact h.2
    obtain ⟨c,t,tt,e⟩:=go p.val F v vp act
    refine ⟨c,?_⟩
    filter_upwards [tt.eventually (nb c),e,fix] with y a b f;exact ⟨t y,a,b.trans f⟩
  obtain ⟨T,cover⟩:=cov
  exact ⟨T,close_subcover den (T.finite_toSet.isClosed_biUnion (fun i _=>((cmp i).image_of_continuousOn (ct i)).isClosed)) cover⟩
end EAC.ResultI.Toric16.FiniteAtlas
end
