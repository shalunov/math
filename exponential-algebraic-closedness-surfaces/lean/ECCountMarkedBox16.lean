module
public import ECCountIsolatedBox16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Return14
variable {d n m q:ℕ}
theorem affine_support_closed (v:HExp q (n+1) m)(c:Vec m):IsClosed {y:Vec n|Fin.cons 1 y∈HSupport v c}:=by
  let f:Vec n→Vec (n+1):=fun y=>Fin.cons 1 y
  have fc:Continuous f:=continuous_pi (fun i=>Fin.cases continuous_const (fun j=>continuous_apply j) i)
  have nz(y:Vec n):f y 0≠0:=one_ne_zero
  have eq:{y:Vec n|f y∈HSupport v c}=⋂H:HBlocks q (n+1),{y|HEval v c (follow H 0 (f y))=0}:=by
    ext y;rw [mem_iInter];constructor
    · exact fun hit H=>hit _ (follow_through H 0 _ (nz y))
    · intro tests H through
      have test:HEval v c (follow H 0 (f y))=0:=tests H
      rw [follow_at H 0 through] at test;exact test
  change IsClosed {y:Vec n|f y∈HSupport v c};rw [eq];apply isClosed_iInter
  intro H;apply isClosed_eq _ continuous_const;apply continuous_iff_continuousAt.mpr;intro y
  exact (heval_ct v).continuousAt.comp (continuousAt_const.prodMk ((follow_ct H 0 (nz y)).comp fc.continuousAt))
theorem marked_box {J:Type}[Finite J](S:Set (Vec n))(E:J→Set (Vec n))(ec:∀j,IsClosed (E j))
    (w:Vec d→Vec n)(z:Vec d)(wt:Torus (w z))
    (iso:∀ᶠt in 𝓝 (0:Vec d),w (z+t)∈S↔t=0)(off:∀i,w z∉E i):
    ∃a b:ℝ,0<a ∧0<b ∧ let K:=closedBall z a;let B:=closedBall (w z) b
      (∀y∈B,Torus y) ∧(∀i,Disjoint B (E i)) ∧
      (∀t∈K,w t∈B→w t∈S→t∈interior K ∧w t∈interior B)∧w z∈S:=by
  classical
  obtain ⟨r,rp,rc⟩:=Metric.mem_nhds_iff.mp iso
  have near:∀ᶠy in 𝓝 (w z),Torus y ∧∀i,y∉E i:=
    (eventually_all.mpr (fun j=>(continuous_apply j).continuousAt.eventually_ne (wt j))).and
      (eventually_all.mpr (fun i=>(ec i).isOpen_compl.mem_nhds (off i)))
  obtain ⟨s,sp,sc⟩:=Metric.mem_nhds_iff.mp near
  have hq:0<r/2:=half_pos rp
  have hy:0<s/2:=half_pos sp
  have all (y) (yb:y∈closedBall (w z) (s/2)):=sc (lt_of_le_of_lt yb (half_lt_self sp))
  refine ⟨r/2,s/2,hq,hy,fun y yb=>(all y yb).1,fun i=>Set.disjoint_left.mpr (fun y yb=>(all y yb).2 i),?_,?_⟩
  · intro t tk _ hit
    have tt:t-z∈ball 0 r:=by rw [mem_ball,dist_zero_right,←dist_eq_norm];exact lt_of_le_of_lt tk (half_lt_self rp)
    have h: t-z=0:=(rc tt).mp (by simpa [add_comm z] using hit)
    obtain rfl:=sub_eq_zero.mp h
    exact ⟨mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hq),mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hy)⟩
  · simpa only [add_zero] using iso.self_of_nhds.mpr rfl
end EAC.ResultI.Return14
end


