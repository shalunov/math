module
public import StrictCompactAtlas16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
open scoped Classical
namespace EAC.ResultI.Toric16.FiniteAtlas
open StrictCone Normal14 Return14 Blow EAC.ResultI.Toric16.Cauchy
variable {n d:ℕ} {J:Type} [Fintype J] {W V:Set (Point n)} {R:Point n→Prop}

structure Sheet (W:Set (Point n)) (M:(Fin n→Bool)→J→BP n) where
  mask:Fin n→Bool
  point:chartVar W mask
  chart:AffineChart (chartVar W mask) (M mask) (n-2) point.val
def Sheet.draw {M:(Fin n→Bool)→J→BP n} (y:Sheet W M):Vec (n-2)→(Fin n→Line):=cubeChart y.mask ∘ y.chart.g

/-- Compact, equal-dimensional, jointly marked chart cover of the actual
W in the projective torus cube. Finitely many compact patches cover it
completely, and their radii may be chosen arbitrarily and independently
before the finite catalogue is selected. -/
theorem global_cover (fib:FiberModel V R W) (M:(Fin n→Bool)→J→BP n)
    (live:∀s j,∃x∈chartVar W s,polyfn (M s j) x≠0)
    (U:Sheet W M→Set (Vec (n-2))) (nb:∀c,U c∈𝓝 0) (cmp:∀c,IsCompact (U c))
    (ct:∀c,ContinuousOn c.chart.g (U c)):
    ∃B:Finset (Sheet W M),compactify (Prod.snd '' W)⊆⋃c∈B,c.draw '' U c:=by
  classical
  let C:=compactify (Prod.snd '' W)
  have regional (x:C):∃O:Set (Fin n→Line),IsOpen O ∧ x.val∈O ∧
      ∃T:Finset (Sheet W M),O∩C⊆⋃c∈T,c.draw '' U c:=by
    let s:=fun i=>atInf (x.val i)
    let p:Vec n:=fun i=>affineValue (x.val i)
    have px:cubeChart s p=x.val:=chart_cover_point _
    have py:p∈chartVar W s:=(affine_charts fib s) ▸ (show cubeChart s p∈C from px ▸ x.property)
    let mk (c:AffineChart (chartVar W s) (M s) (n-2) p):Sheet W M:=⟨s,⟨p,py⟩,c⟩
    obtain ⟨w,hw⟩:=fib.irred.1
    have tr:flip s w.2∈locus W s:=⟨_,⟨w,hw,rfl⟩,rfl⟩
    obtain ⟨T,near⟩:=local_cover (chart_prime fib s) (M s) ⟨_,to_hull tr,torus_locus fib.closed s tr⟩ (live s) (chart_degree fib s) ⟨p,py⟩
      (U∘mk) (fun c=>nb (mk c)) (fun c=>cmp (mk c)) (fun c=>ct (mk c))
    obtain ⟨N,openN,sub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
    obtain ⟨O,os,op,po⟩:=_root_.mem_nhds_iff.mp openN
    refine ⟨cubeChart s '' O,(cube_open s).isOpenMap _ op,⟨p,po,px⟩,T.image mk,?_⟩
    rintro z ⟨⟨q,oq,rfl⟩,zc⟩
    have qy:q∈chartVar W s:=(affine_charts fib s) ▸ zc
    obtain ⟨c,cm,⟨t,tu,h⟩⟩:=mem_iUnion₂.mp (sub ⟨os oq,qy⟩)
    exact mem_iUnion₂.mpr ⟨mk c,Finset.mem_image.mpr ⟨c,cm,rfl⟩,t,tu,congrArg (cubeChart s) h⟩
  choose O op has B cover using regional
  obtain ⟨T,sub⟩:=(compactify_compact (Prod.snd '' W)).elim_finite_subcover O op (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,has _⟩)
  refine ⟨T.biUnion B,fun x hx=>?_⟩
  obtain ⟨p,pm,inO⟩:=mem_iUnion₂.mp (sub hx)
  obtain ⟨c,cm,mem⟩:=mem_iUnion₂.mp (cover p ⟨inO,hx⟩)
  exact mem_iUnion₂.mpr ⟨c,Finset.mem_biUnion.mpr ⟨p,pm,cm⟩,mem⟩
end EAC.ResultI.Toric16.FiniteAtlas
end
