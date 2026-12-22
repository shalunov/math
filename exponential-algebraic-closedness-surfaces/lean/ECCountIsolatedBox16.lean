module
public import ECCountAdditiveGuard16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Return14
variable {d n:ℕ}
theorem UniformAffineReturn.upper_seq {X:ℕ→Vec d→Set (Vec n)}{K:Set (Vec d)}{S:Set (Vec n)}
    (h:UniformAffineReturn X K S)(closed:IsClosed S){j:ℕ→ℕ}(top:Tendsto j atTop atTop)
    {t:ℕ→Vec d}(tk:∀m,t m∈K){y:ℕ→Vec n}(xy:∀m,y m∈X (j m) (t m)){a:Vec n}(lim:Tendsto y atTop (𝓝 a)):a∈S:=by
  by_contra outside
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds outside)
  let B:=closedBall a (r/2)
  have dis:Disjoint B S:=Set.disjoint_left.mpr (fun z zb=>sub (lt_of_le_of_lt zb (half_lt_self rp)))
  have ex:=top.eventually (h.1 B (isCompact_closedBall ..) dis)
  obtain ⟨m,em,ym⟩:=(ex.and (lim.eventually (Metric.closedBall_mem_nhds a (half_pos rp)))).exists
  exact Set.disjoint_left.mp (em _ (tk m)) (xy m) ym
/-- The moving actual supports have a single positive residual barrier on
the boundary of the marked box, even when they are singular or reducible. -/
theorem isolated_box_gap (X:ℕ→Vec d→Set (Vec n))(S:Set (Vec n))(wave:Vec d→Vec n)(g:ℕ→Vec d→Vec n)
    (K:Set (Vec d))(B:Set (Vec n))(kcp:IsCompact K)(bcp:IsCompact B)(closed:IsClosed S)
    (ret:UniformAffineReturn X K S)(ct:Continuous wave)(con:TendstoUniformlyOn g wave atTop K)
    (iso:∀z∈K,wave z∈B→wave z∈S→z∈interior K ∧wave z∈interior B):
    ∃δ:ℝ,0<δ ∧∀ᶠ j in atTop,∀z∈K,∀y∈B,y∈X j z→‖y-g j z‖≤δ→z∈interior K ∧y∈interior B:=by
  let E:=(K×ˢB)\((interior K)×ˢ(interior B))
  have ec:IsCompact E:=(kcp.prod bcp).diff (isOpen_interior.prod isOpen_interior)
  let D (j:ℕ):Set (Vec d×Vec n):={v|v∈E ∧v.2∈X j v.1}
  let res (v:Vec d×Vec n):=v.2-wave v.1
  have upper:UpperSupport D (fun _ x=>x) {x|x.2∈S}:=by
    intro j top w hw a lim
    have sndlim:Tendsto (fun i=>(w i).2) atTop (𝓝 a.2):= (continuous_snd.continuousAt.tendsto (x:=a)).comp lim
    exact ret.upper_seq closed top (fun i=>(hw i).1.1.1) (fun i=>(hw i).2) sndlim
  obtain ⟨η,ηp,N,bd⟩:=eventual_edge D (fun _ x=>x) E {x|x.2∈S} ec (fun _ _ h=>h.1) upper res
    (continuous_snd.sub (ct.comp continuous_fst)).continuousOn (by
      rintro ⟨z,y⟩ ⟨⟨zk,yb⟩,out⟩ ys eq
      have ye:y=wave z:=sub_eq_zero.mp eq;subst y;exact out (iso _ zk yb ys))
  refine ⟨η/3,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,(Metric.tendstoUniformlyOn_iff.mp con) (η/3) (by positivity)] with j jn near z zk y yb xy small
  by_contra out
  have bnd:=bd j jn (z,y) ⟨⟨⟨zk,yb⟩,out⟩,xy⟩
  change η≤‖y-wave z‖ at bnd
  have sm:=near z zk
  have ba:=dist_triangle y (g j z) (wave z)
  rw [dist_comm] at sm
  simp only [dist_eq_norm] at sm ba
  linarith
end EAC.ResultI.Return14
end

