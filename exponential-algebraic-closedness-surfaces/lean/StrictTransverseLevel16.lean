module
public import StrictCurveLogGerm16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n:ℕ} {W:Set (Point n)}
/-- Every nonempty principal open on an actual toric curve contains a
regular holomorphic arc crossing each prescribed real logarithmic level
transversely. The real normal is arbitrary, not necessarily rational. -/
theorem curve_transverse_level (fib:Model W 1) (N:Space n) (live:∃w∈Trop W,pairing N w≠0)
    (Q:MvPolynomial (Coord n) ℂ) (good:∃q∈W,eval (coords q) Q≠0) (r:ℝ):
    ∃q∈W,eval (coords q) Q≠0∧amoebaPlane N q=r ∧∃g:ℂ→Vec n,∃z:ℂ,
      g z=q.2 ∧AnalyticAt ℂ g z ∧normalSpeed N g z≠0 ∧
      ∀ᶠ y in 𝓝 z,(q.1,g y)∈W∧eval (coords (q.1,g y)) Q≠0:=by
  obtain ⟨q,qW,qn,qr,g,x,eq,an,higher,valid⟩:=curve_cross_germ fib N live Q good r
  have tor:Torus (g x):=eq ▸ fib.closed.1 _ qW
  have level:pairing N (logvec (g x))=r:=eq ▸ qr
  have tg:∀ᶠz in 𝓝 x,Torus (g z):=eventually_all.mpr (fun i=>(analyticAt_pi_iff.mp an i).continuousAt.eventually_ne (tor i))
  have move:∃ᶠz in 𝓝 x,logGerm N g x z≠logGerm N g x x:=by
    apply (higher.and_eventually tg).mono
    intro z ⟨hi,hz⟩ e
    have re:=congrArg Complex.re e
    rw [logGerm_real N g tor hz,logGerm_at N g tor,level] at re
    change _=0 at re;linarith
  have zero:∀ᶠz in 𝓝 x,z=0→z=x:=by
    by_cases h:x=0
    · exact Eventually.of_forall (fun z hz=>hz.trans h.symm)
    · filter_upwards [continuousAt_id.eventually_ne h] with z nz hz;exact (nz hz).elim
  let S:Set ℂ:={z|AnalyticAt ℂ g z∧Torus (g z)∧deriv (logGerm N g x) z=normalSpeed N g z∧
      (z≠0→(q.1,g z)∈W∧eval (coords (q.1,g z)) Q≠0)∧(z=0→z=x)}
  have s:S∈𝓝 x:=an.eventually_analyticAt.and (tg.and ((logGerm_speed N g an tor).and (valid.and zero)))
  obtain ⟨O,os,op,ox⟩:=_root_.mem_nhds_iff.mp s
  obtain ⟨z,oz,zx,re,d⟩:=regular_same_real (logGerm_analytic N g an tor) move O (op.mem_nhds ox)
  obtain ⟨za,zt,ds,zv,zz⟩:=os oz
  have nz:z≠0:=fun h=>zx (zz h)
  obtain ⟨wz,qnz⟩:=zv nz
  refine ⟨(q.1,g z),wz,qnz,?_,g,z,rfl,za,ds ▸ d,?_⟩
  · rw [logGerm_real N g tor zt,logGerm_at N g tor,level] at re
    change _=0 at re;change pairing N (logvec (g z))=r;linarith
  · filter_upwards [op.mem_nhds oz,continuousAt_id.eventually_ne nz] with y hy hn
    exact (os hy).2.2.2.1 hn
end EAC.ResultI.Phase15
end
