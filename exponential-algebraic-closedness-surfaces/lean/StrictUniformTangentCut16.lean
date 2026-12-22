module
public import StrictTransverseTangentCut16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.Tropical
variable {E F I:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Finite I]

/-- One genuine uniform cone in the selected cell, through the original
center. Its output directions range over an open set in the whole cut
target subspace and all use one common positive radial interval. -/
theorem uniform_subspace_cone (P:I→Cell E) (N:E→L[ℝ]F) (hd:PureDim (F:=F) P) (bal:Balanced P)
    (z:E) (hz:z∈retained P N) (Q:Submodule ℝ F):
    ∃i,∃g:(P i).Good N,z∈(P i).carrier ∧ ∃O:Set Q,IsOpen O ∧ O.Nonempty ∧
      ∃δ:ℝ,0<δ ∧ ∀u∈O,∀t:ℝ,0≤t→t<δ→z+t•((P i).back N (hd i) g u.val)∈(P i).carrier:=by
  obtain ⟨i,g,zp,O,op,⟨q,qo⟩,all⟩:=subspace_cone P N hd bal z hz Q
  let B:=(P i).back N (hd i) g
  let x:ℝ×Q→E:=fun p=>z+p.1 • B p.2.val
  have ct:Continuous x:=continuous_const.add (continuous_fst.smul (B.continuous.comp (continuous_subtype_val.comp continuous_snd)))
  have inactive (k:Fin (P i).m):∀ᶠp in 𝓝 ((0:ℝ),q),
      ¬(P i).active z k→ (P i).a k (x p-(P i).o) ≤ (P i).b k:=by
    by_cases ac:(P i).active z k
    · exact .of_forall fun _ no=>(no ac).elim
    have lt:=lt_of_le_of_ne (zp.2 k) ac
    have c:Continuous (fun p:ℝ×Q=>(P i).a k (x p-(P i).o)):=((P i).a k).continuous.comp (ct.sub continuous_const)
    have near:=(c.continuousAt (x:=((0:ℝ),q))).tendsto.eventually_lt tendsto_const_nhds
      (show (P i).a k (x (0,q)-(P i).o)<(P i).b k by simpa [x] using lt)
    exact near.mono fun p ok _=>ok.le
  have event:∀ᶠp:ℝ×Q in 𝓝 ((0:ℝ),q),p.2∈O ∧ ∀k,¬(P i).active z k→(P i).a k (x p-(P i).o)≤(P i).b k:=
    (continuous_snd.continuousAt.tendsto.eventually (op.mem_nhds qo)).and (eventually_all.mpr inactive)
  obtain ⟨δ,pos,inc⟩:=Metric.mem_nhds_iff.mp event
  refine ⟨i,g,zp,ball q δ,isOpen_ball,⟨q,mem_ball_self pos⟩,δ,pos,fun u uq t non lt=>?_⟩
  have v:dist t 0<δ:=by simpa [Real.dist_eq,abs_of_nonneg non] using lt
  have inside:=inc (show (t,u)∈ball ((0:ℝ),q) δ by simpa [mem_ball,Prod.dist_eq,max_lt_iff] using And.intro v uq)
  change x (t,u)-(P i).o∈(P i).S ∧ _
  constructor
  · change (z+_)-(P i).o∈_;rw [add_sub_right_comm]
    exact (P i).S.add_mem zp.1 ((P i).S.smul_mem t ((P i).back_mem N (hd i) g _))
  intro k
  by_cases ac:(P i).active z k
  · change (P i).a k ((z+t • B u.val)-(P i).o)≤_
    rw [add_sub_right_comm,map_add,ac,map_smul,smul_eq_mul]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos non (all u inside.1 k ac))
  exact inside.2 k ac
end EAC.Tropical
end
