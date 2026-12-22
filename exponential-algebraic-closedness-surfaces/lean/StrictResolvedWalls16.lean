module
public import StrictRootGerm16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Newton EAC.ResultI.Toric16.Cauchy
variable {d:ℕ} {J:Type} [Fintype J] [Nonempty J]

/-- A converging arbitrary indexed sample (not necessarily a curve, and not
assumed off the discriminant) is lifted by one recentered analytic chart.
All old base monomials are simultaneously retained as monomials. -/
theorem resolved_walls {I:Type*} (F:Ultrafilter I) (x:I→Vec (d+1)) (c:Vec (d+1)) (xc:Tendsto x F (𝓝 c))
    (g:J→Vec d→ℂ) (a:J→J→Fin d→ℕ) (an:∀j,∀z∈cube d,AnalyticAt ℂ (g j) z)
    (gaps:∀j k,j≠k→∀z∈cube d,NamedAt z (a j k) (fun w=>g j w-g k w))
    (U:Set (Vec (d+1))) (op:IsOpen U) (cin:c∈U)
    (small:∀z∈U,Fin.tail z∈cube d ∧ ∃j,‖z 0-g j (Fin.tail z)‖≤1):
    ∃h:Vec (d+1)→Vec (d+1),h 0=c ∧ AnalyticAt ℂ h 0 ∧
      (∀j,IsMonomial (wall g j ∘ h)) ∧ (∀a:Fin d→ℕ,IsMonomial (fun t=>monom a (Fin.tail (h t)))) ∧
      ∃v:I→Vec (d+1),Tendsto v F (𝓝 0) ∧ (h∘v)=ᶠ[F]x:=by
  classical
  obtain ⟨L,cover,pieces⟩:=wall_atlas g a gaps
  have ct (j):ContinuousOn (g j) (cube d):=fun z hz=>(an j z hz).continuousAt.continuousWithinAt
  have all:=patches_cover g ct L cover U op (fun z hz=>(small z hz).1) (fun z hz=>(small z hz).2)
  have pick:∀ᶠ i in F,∃j,∃T∈L j,x i∈patch g j T '' region g j T:=by
    filter_upwards [xc.eventually (op.mem_nhds cin)] with i hi
    obtain ⟨j,m⟩:=mem_iUnion.mp (all hi);obtain ⟨T,ht,elt⟩:=mem_iUnion₂.mp m;exact ⟨j,T,ht,elt⟩
  obtain ⟨j,hj⟩:=F.eventually_exists_iff.mp pick
  obtain ⟨T,ht,live⟩:=(F.eventually_exists_mem_iff (L j).finite_toSet).mp hj
  obtain ⟨p,hp,w,wp,eq⟩:=compact_lift F x (patch g j T) _ (region_compact g j T) live
  let h (z:Vec (d+1)):=patch g j T (p+z)
  let v (i:I):=w i-p
  have z0:Tendsto v F (𝓝 0):=by simpa [v] using wp.sub_const p
  have id:(h∘v)=ᶠ[F]x:=eq.mono (fun i e=>by simpa [h,v,add_sub_cancel] using e.2)
  have ah:AnalyticAt ℂ h 0:=clean_shift T p j g an hp
  have h0:h 0=c:=tendsto_nhds_unique (ah.continuousAt.tendsto.comp z0) (xc.congr' id.symm)
  refine ⟨h,h0,ah,?_,?_,v,z0,id⟩
  · intro k;obtain ⟨e,fac⟩:=pieces j T ht p hp k
    exact recenter p e _ fac
  intro e
  have mono:NamedAt p (T.order (tailRow e)) (fun t=>monom e (Fin.tail (patch g j T t))):=by
    refine ⟨fun _=>1,analyticAt_const,one_ne_zero,Eventually.of_forall fun z=>?_⟩
    change monom e (Fin.tail (plot g j (T.map z)))=monom (T.order (tailRow e)) z*1
    rw [tail_plot,mul_one,←T.pull,tail_monom]
  exact recenter p _ _ mono

end EAC.ResultI.Toric16.Blow
end
