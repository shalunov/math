module
public import ProjectiveEndsMixed16
public import StrictProjectiveModel16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Pivot15.Ends
open Weighted15 Weighted15.BiProjective16
variable {n m:ℕ}
def slowInfinity (n m:ℕ):Set (Mat (n+1) × Mat (m+1)):={p|p.2 0 0=0}
theorem slowInfinity_closed (n m:ℕ):IsClosed (slowInfinity n m):=isClosed_eq (by fun_prop) continuous_const
theorem compact_cluster {ι:Type} (U:Ultrafilter ι)(S:Set (Vec n))(B:Rows m n)(x:ι→Vec n)
    (inside:∀i,x i∈S)(far:Tendsto (fun i=>‖x i‖) (U:Filter ι) atTop):
    ∃p∈atInfinity S (graphPoint B),Tendsto (graphPoint B∘x) (U:Filter ι) (𝓝 p):=by
  let j:=graphPoint B∘x
  have v:graphClosure S B∈U.map j:=(show ∀ᶠ i in (U:Filter ι),j i∈graphClosure S B from
    Eventually.of_forall (fun i=>subset_closure ⟨x i,inside i,rfl⟩))
  obtain ⟨p,_,lim⟩:=(compact_graph S B).ultrafilter_le_nhds' (U.map j) v
  have cv:Tendsto j (U:Filter ι) (𝓝 p):=lim
  refine ⟨p,mem_iInter.mpr (fun r=>mem_closure_of_tendsto cv ((far.eventually_gt_atTop r).mono fun i big=>⟨x i,⟨inside i,big⟩,rfl⟩)),cv⟩
theorem homogeneous_height (x:Vec n):proj (hom x) 0 0=(((‖hom x‖)⁻¹:ℝ):ℂ)^2:=by
  simp [proj,hom,inv_pow]
theorem homogeneous_bound (x:Vec n):‖x‖≤‖hom x‖:=(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  (fun i=>norm_le_pi_norm (hom x) i.succ)
theorem escaping_image {ι:Type}(F:Filter ι)(B:Rows m n)(x:ι→Vec n)
    (far:Tendsto (fun i=>‖addMap B (x i)‖) F atTop):Tendsto (fun i=>‖x i‖) F atTop:=by
  let c:Vec n→L[ℂ]Vec m:=(StrictCone.integralRows B).toContinuousLinearMap
  have id (i):c (x i)=addMap B (x i):=StrictCone.integralRows_apply B _
  apply tendsto_atTop.mpr;intro b
  filter_upwards [far.eventually_gt_atTop (‖c‖*max 0 b)] with i big
  by_contra! small
  exact big.not_ge ((id i ▸ c.le_opNorm (x i)).trans (mul_le_mul_of_nonneg_left (small.le.trans (le_max_right _ _)) (norm_nonneg _)))
theorem infinite_slow_point {V:Set (Point n)} (hv:Hyp V)(B:Rows m n)(i:Fin m)(non:B i≠0):
    (atInfinity (addClosure V) (graphPoint B)∩slowInfinity n m).Nonempty:=by
  choose p pin big using fun k:ℕ=>free_row_unbounded hv (B i) non k
  let x:=fun k=>(p k).1
  let U:=Ultrafilter.of (atTop:Filter ℕ)
  have far:Tendsto (fun j=>‖addMap B (x j)‖) (U:Filter ℕ) atTop:=
    tendsto_atTop_mono (fun j=>(big j).le.trans (norm_le_pi_norm (addMap B (x j)) i)) (tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _))
  obtain ⟨z,hit,lim⟩:=compact_cluster U (addClosure V) B x (fun j _ _ van=>van _ (pin j)) (escaping_image _ B x far)
  have fg:=tendsto_atTop_mono (fun j=>homogeneous_bound (addMap B (x j))) far
  have small:Tendsto (fun j=>proj (hom (addMap B (x j))) 0 0) (U:Filter ℕ) (𝓝 0):=by
    simp_rw [homogeneous_height]
    simpa only [Function.comp_def,Pi.inv_apply,Complex.ofReal_zero,zero_pow (by decide:2≠0)] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp fg.inv_tendsto_atTop).pow 2
  refine ⟨z,hit,tendsto_nhds_unique ?_ small⟩
  exact (show Continuous (fun y:Mat (n+1) × Mat (m+1)=>y.2 0 0) by fun_prop).continuousAt.tendsto.comp lim
theorem finite_slow_point {ι:Type}(U:Ultrafilter ι)(S:Set (Vec n))(B:Rows m n)(x:ι→Vec n)
    (inside:∀i,x i∈S)(far:Tendsto (fun i=>‖x i‖) (U:Filter ι) atTop)
    (y:Vec m)(conv:Tendsto (addMap B∘x) (U:Filter ι) (𝓝 y)):
    (atInfinity S (graphPoint B)\slowInfinity n m).Nonempty:=by
  obtain ⟨z,hit,lim⟩:=compact_cluster U S B x inside far
  have id:z.2=proj (hom y):=tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp lim)
    ((proj_cont (hom_ne y)).tendsto.comp (hom_cont.continuousAt.tendsto.comp conv))
  refine ⟨z,hit,?_⟩;change z.2 0 0≠0;rw [id];exact pivot_iff.mpr (show (1:ℂ)≠0 from one_ne_zero)
end EAC.ResultI.Pivot15.Ends
end
