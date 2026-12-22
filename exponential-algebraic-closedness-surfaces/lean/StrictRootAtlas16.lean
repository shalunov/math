module
public import StrictFinitePatch16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Newton
variable {d:ℕ} {J:Type} [Fintype J]

def patch (g:J→Vec d→ℂ) (j:J) (T:Recipe (d+1)):=plot g j∘T.map
theorem images_closed (g:J→Vec d→ℂ) (ct:∀j,ContinuousOn (g j) (cube d)) (L:J→List (Recipe (d+1))):
    IsClosed (⋃j,⋃T∈L j,patch g j T '' region g j T):=by
  apply isClosed_iUnion_of_finite;intro j
  apply (L j).finite_toSet.isClosed_biUnion;intro T ht
  apply IsCompact.isClosed;apply (region_compact ..).image_of_continuousOn
  exact (plot_ct g ct j).comp (continuous_iff_continuousAt.mpr (fun z=>(T.analytic z).continuousAt)).continuousOn
    (fun x h=>T.inside (region_sub _ _ _ h))

/-- Finite root-wise charts cover literally all points of the target patch,
not just generic configurations or chosen approaches to an exceptional fibre. -/
theorem patches_cover [Nonempty J] (g:J→Vec d→ℂ) (ct:∀j,ContinuousOn (g j) (cube d))
    (L:J→List (Recipe (d+1))) (cov:∀j,Covers (L j)) (U:Set (Vec (d+1))) (op:IsOpen U)
    (ht:∀x∈U,Fin.tail x∈cube d) (small:∀x∈U,∃j,‖x 0-g j (Fin.tail x)‖≤1):
    U⊆⋃j,⋃T∈L j,patch g j T '' region g j T:=by
  classical
  let Z:=⋃j,⋃T∈L j,patch g j T '' region g j T
  let G:={x:Vec (d+1)|Torus (Fin.tail x) ∧ ∀j,x 0≠g j (Fin.tail x)}
  have dense:Dense G:=dense_plot _
  have hit:G∩U⊆Z:=by
    intro x ⟨gx,ux⟩
    obtain ⟨j,_,mn⟩:=Finset.exists_min_image Finset.univ (fun j=>‖x 0-g j (Fin.tail x)‖) Finset.univ_nonempty
    obtain ⟨i,sm⟩:=small x ux
    let y:=pre g j x
    have yo:Torus y:=fun k=>Fin.cases (sub_ne_zero.mpr (gx.2 j)) (fun l=>gx.1 l) k
    have sy:y∈cube _:=fun k=>Fin.cases ((mn i (Finset.mem_univ _)).trans sm) (fun l=>ht x ux l) k
    obtain ⟨T,t,z,hz,eq⟩:=cov j y sy
    have out:patch g j T z=x:=(congrArg (plot g j) eq).trans (plot_pre ..)
    apply mem_iUnion.mpr;refine ⟨j,mem_iUnion₂.mpr ⟨T,t,z,subset_closure ?_,out⟩⟩
    refine ⟨hz,T.reflect (eq ▸ yo),?_⟩
    intro k;change ‖T.map z 0‖≤‖patch g j T z 0-g k (Fin.tail (T.map z))‖
    rw [out,eq];exact mn k (Finset.mem_univ _)
  intro x hx;by_contra no
  let O:=U∩Zᶜ
  have openO:IsOpen O:=op.inter (images_closed g ct L).isOpen_compl
  obtain ⟨v,hv,gv⟩:=dense.inter_open_nonempty _ openO ⟨x,hx,no⟩
  exact hv.2 (hit ⟨gv,hv.1⟩)

end EAC.ResultI.Toric16.Blow
end
