module
public import ECCountPhysicalIsolation16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
namespace EAC.ResultI.Return14
/-- A compact set in the exact constrained slice can be thickened into the
whole locally compact space. One single scalar, applied ONLY to the extra
equations, preserves the positive residual boundary gap. No uniform
convergence of an entire family on thickened slices is assumed. -/
theorem thicken_slice {X E F:Type*}[TopologicalSpace X][T2Space X][LocallyCompactSpace X]
    [NormedAddCommGroup E][NormedAddCommGroup F]
    (H:X→E)(r:X→F)(hH:Continuous H)(hr:Continuous r)(K O:Set X)(kcp:IsCompact K)
    (hk:K⊆H ⁻¹' {0})(hop:IsOpen O)(good:K⊆O)(δ:ℝ)(δp:0<δ)
    (edge:∀x∈K,‖r x‖≤δ→K∈𝓝[H ⁻¹' {0}] x):
    ∃C:Set X,IsCompact C ∧K⊆interior C ∧C⊆O ∧∃weight:ℝ,0<weight ∧
      ∀x∈C,x∉interior C→δ≤max (weight*‖H x‖) ‖r x‖:=by
  let S:=H ⁻¹' ({0}:Set E)
  let P:=S∩{x|‖r x‖≤δ}
  have pc:IsClosed P:=(isClosed_singleton.preimage hH).inter (isClosed_le hr.norm continuous_const)
  let bad:=P\K
  have sep:K⊆(closure bad)ᶜ:=by
    intro x xk near
    have xp:x∈P:=closure_minimal (show bad⊆P from fun _ h=>h.1) pc near
    obtain ⟨U,hu,us⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (edge x xk xp.2)
    obtain ⟨z,zu,zb⟩:=mem_closure_iff_nhds.mp near U hu
    exact zb.2 (us ⟨zu,zb.1.1⟩)
  obtain ⟨C,cc,inside,cb⟩:=exists_compact_between kcp (hop.inter isClosed_closure.isOpen_compl) (subset_inter good sep)
  let B:=frontier C∩{x|‖r x‖≤δ}
  have bc:IsCompact B:=(cc.inter_right isClosed_frontier).inter_right (isClosed_le hr.norm continuous_const) |>.of_isClosed_subset
    (isClosed_frontier.inter (isClosed_le hr.norm continuous_const)) (fun x hx=>⟨⟨cc.isClosed.closure_subset hx.1.1,hx.1⟩,hx.2⟩)
  have live (x) (hx:x∈B):H x≠0:=by
    intro zero
    have xc:x∈C:=cc.isClosed.closure_subset hx.1.1
    have zbad:x∈bad:=⟨⟨zero,hx.2⟩,fun hit=>hx.1.2 (inside hit)⟩
    exact (cb xc).2 (subset_closure zbad)
  refine ⟨C,cc,inside,fun x hx=>(cb hx).1,?_⟩
  rcases B.eq_empty_or_nonempty with empty|nonempty
  · refine ⟨1,one_pos,fun x xc ni=>?_⟩
    apply le_max_of_le_right;by_contra! lt
    have mem:x∈B:=⟨⟨subset_closure xc,ni⟩,lt.le⟩
    simpa only [empty,notMem_empty] using mem
  obtain ⟨y,yb,min⟩:=bc.exists_isMinOn nonempty hH.norm.continuousOn
  have yp:0<‖H y‖:=norm_pos_iff.mpr (live y yb)
  refine ⟨δ/‖H y‖,div_pos δp yp,fun x xc ni=>?_⟩
  by_cases low:‖r x‖≤δ
  · have xb:x∈B:=⟨⟨subset_closure xc,ni⟩,low⟩
    apply le_max_of_le_left
    calc δ=(δ/‖H y‖)*‖H y‖:=(div_mul_cancel₀ δ yp.ne').symm
         _≤_:=mul_le_mul_of_nonneg_left (min xb) (div_nonneg δp.le yp.le)
  exact le_max_of_le_right (le_of_not_ge low)
end EAC.ResultI.Return14
end


