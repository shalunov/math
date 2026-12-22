module
public import StrictAtlasTransverse16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n d:ℕ} {J:Type} [Fintype J] {W:Set (Point n)}
/-- Reverse local fan detection on the actual torus. If one real d-row
projection of the genuine Laurent tropicalization contains an open set,
its complex logarithmic wedge is NONZERO on a real analytic (indeed
holomorphic) torus chart of the variety, avoiding every specified proper
polynomial cut. No compactification or normal-crossing charts assumed. -/
theorem fan_to_wedge (fib:Model W d) (N:Matrix (Fin d) (Fin n) ℝ) (U:Set (Space d))
    (op:IsOpen U) (hne:U.Nonempty) (sp:U⊆N.mulVec '' Trop W)
    (f:J→Vec n→ℂ) (hf:∀j,Poly (f j)) (fn:∀j,∃p∈W,f j p.2≠0):
    ∃s:Vec d→Vec n,∃t:Vec d,AnalyticAt ℂ s t ∧Torus (s t) ∧
      (∀ᶠ z in 𝓝 t,s z∈Prod.snd '' W ∧∀j,f j (s z)≠0) ∧
      invariantForm (N.map (algebraMap ℝ ℂ)) (fun i z=>s z i) t axis≠0:=by
  classical
  obtain ⟨p,pm⟩:=fib.irred.1
  have poly(j:Fin n⊕J):Poly (marks f j):=by
    cases j with
    | inl i=>exact .x i
    | inr i=>exact hf i
  have live(j:Fin n⊕J):∃z∈W,marks f j z.2≠0:=by
    cases j with
    | inl i=>exact ⟨p,pm,fib.closed.1 _ pm i⟩
    | inr i=>exact fn i
  obtain ⟨B,cov⟩:=global_signed_gen fib (marks f) poly live
  obtain ⟨c,_,order⟩:=full_chart fib B cov N U op hne sp
  obtain ⟨t,tor,inside,member,avoid,wed⟩:=chart_wedge c _ order
  let g (z:Vec d):Vec n:=fun i=>chartMonomial (atlasOrder c) (fun i=>c.unit (.inl i)) i z
  have torN:∀ᶠz in 𝓝 t,Torus z:=eventually_all.mpr fun i=>(continuous_apply i).continuousAt.eventually_ne (tor i)
  have near:∀ᶠz in 𝓝 t,c.orig z=g z ∧ g z∈Prod.snd '' W ∧∀j,f j (g z)≠0:=by
    filter_upwards [torN,isOpen_ball.mem_nhds inside] with z tz hz
    have eq:c.orig z=g z:=funext fun i=>c.mark (.inl i) z hz tz
    refine ⟨eq,eq ▸ (c.genuine z hz tz).2,fun j=>?_⟩
    rw [←eq,show f j (c.orig z)=c.unit (.inr j) z*chi (c.order (.inr j)) z from c.mark (.inr j) z hz tz]
    exact mul_ne_zero (c.unit_at _ _ hz).2 (mon_torus (fun _:Fin 1=>c.order (.inr j)) tz 0)
  have cf:AnalyticAt ℂ g t:=analyticAt_pi_iff.mpr fun i=>chartMonomial_analytic _ _ _ tor (fun i=>(c.unit_at (.inl i) t inside).1) i
  have tr:Torus (c.orig t):=flip_torus _ (c.genuine t inside tor).1
  exact ⟨g,t,cf,(mem_of_mem_nhds near).1 ▸ tr,near.mono (fun z h=>h.2),wed⟩
end EAC.ResultI.Phase15
end
