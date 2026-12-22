module
public import WeightedAreaProbe16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
theorem physical_partition {K:Set Plane}(kc:IsCompact K)(U:K→Set Plane)(nb:∀x:K,U x∈𝓝 x.val):
    ∃J:Finset K,∃ρ:J→Plane→ℝ,(∀j,ContDiff ℝ 2 (ρ j) ∧HasCompactSupport (ρ j) ∧tsupport (ρ j)⊆U j.val ∧∀q,0≤ρ j q) ∧
      ∀p∈K,(fun q=>∑j,ρ j q) =ᶠ[𝓝 p] fun _=>1:=by
  choose r rp cl using fun x=>Metric.nhds_basis_closedBall.mem_iff.mp (nb x)
  let V(x:K):Set Plane:=ball x.val (r x/2)
  have cover:K⊆⋃x,V x:=fun p kp=>mem_iUnion.mpr ⟨⟨p,kp⟩,mem_ball_self (half_pos (rp _))⟩
  obtain ⟨J,cc⟩:=kc.elim_finite_subcover V (fun _=>isOpen_ball) cover
  let b(j:J):Plane→ℝ:=probe j.val.val (r j.val)
  let H(q):=∑j:J,b j q;let P(q):=∏j:J,(1-b j q)
  let D(q):=H q+P q
  have nn(j:J)(q):0≤b j q:=probe_nn _ _ _
  have ub(j:J)(q):b j q≤1:=probeBase.le_one
  have dp(q):0<D q:=by
    by_cases e:∃j:J,0<b j q
    · obtain ⟨j,h⟩:=e;have le:b j q≤H q:=Finset.single_le_sum (f:=fun i:J=>b i q) (fun i _=>nn i q) (Finset.mem_univ j)
      have pp:0≤P q:=Finset.prod_nonneg (fun i _=>sub_nonneg.mpr (ub i q))
      exact add_pos_of_pos_of_nonneg (h.trans_le le) pp
    · have z(j:J):b j q=0:=le_antisymm (le_of_not_gt fun h=>e ⟨j,h⟩) (nn j q)
      simp [D,P,H,z]
  have bc(j:J):ContDiff ℝ 2 (b j):=probe_smooth _ _
  have ps (T:Finset J):ContDiff ℝ 2 (fun q=>∏i∈T,(1-b i q)):=by
    induction T using Finset.induction_on with
    | empty=>simpa using (contDiff_const (c:=(1:ℝ)) : ContDiff ℝ 2 (fun _:Plane=>(1:ℝ)))
    | @insert i s ni ih=>simpa only [Finset.prod_insert ni] using (contDiff_const.sub (bc i)).mul ih
  have dc:ContDiff ℝ 2 D:=(ContDiff.sum fun i _=>bc i).add (ps Finset.univ)
  let ρ(j:J)(q:Plane):=b j q/D q
  refine ⟨J,ρ,?_,?_⟩
  · intro j
    have sub:tsupport (ρ j)⊆closedBall j.val.val (r j.val):=by
      apply closure_minimal _ isClosed_closedBall
      intro q nz;by_contra out;have high:r j.val<‖q-j.val.val‖:=by simpa [mem_closedBall,dist_eq_norm] using out
      exact nz (by change b j q/D q=0;have zz:b j q=0:=(probe_high (rp _) high).eq_of_nhds;rw [zz,zero_div])
    exact ⟨(bc j).div dc (fun q=>(dp q).ne'),(isCompact_closedBall ..).of_isClosed_subset isClosed_closure sub,sub.trans (cl _),fun q=>div_nonneg (nn _ _) (dp q).le⟩
  · intro p pk;obtain ⟨j,jn⟩:=mem_iUnion.mp (cc pk);obtain ⟨jm,inV⟩:=mem_iUnion.mp jn
    let i:J:=⟨j,jm⟩
    have one:b i =ᶠ[𝓝 p] fun _=>1:=probe_low (rp j) (by change dist p j.val<r j/2 at inV;simpa [dist_eq_norm] using inV)
    filter_upwards [one] with q oq
    have z:P q=0:=Finset.prod_eq_zero (Finset.mem_univ i) (by rw [oq,sub_self])
    change (∑i:J,b i q/D q)=1
    rw [←Finset.sum_div,←show H q=∑i:J,b i q from rfl,show D q=H q from by simp [D,z]]
    have v:=dp q;rw [show D q=H q from by simp [D,z]] at v;exact div_self v.ne'
end EAC.ResultI.Weighted15.Divisor16
end
