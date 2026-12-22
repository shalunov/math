module
public import StrictFanToWedge16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n d:ℕ} {J:Type} [Fintype J] {W:Set (Point n)} {f:J→Vec n→ℂ}
theorem chart_wedge_of_rank (c:SignedChart W (marks f) d) (N:Matrix (Fin d) (Fin n) ℝ)
   (un:(N.mulVecLin.comp (realRows (atlasOrder c))).range=⊤):
    ∃s:Vec d→Vec n,∃t:Vec d,AnalyticAt ℂ s t ∧Torus (s t) ∧
      (∀ᶠ z in 𝓝 t,s z∈Prod.snd '' W ∧∀j,f j (s z)≠0) ∧
      invariantForm (N.map (algebraMap ℝ ℂ)) (fun i z=>s z i) t axis≠0:=by
  classical
  have order:((N.map (algebraMap ℝ ℂ))*castOrders (atlasOrder c)).det≠0:=by
    let M:Matrix (Fin n) (Fin d) ℝ:=fun i j=>(atlasOrder c i j:ℝ)
    have realEq (x:Space d):M.mulVec x=realRows (atlasOrder c) x:=by funext i;rw [realRows_coord];rfl
    have onto:Function.Surjective (N*M).mulVec:=by
      intro z;obtain ⟨t,et⟩:=(LinearMap.range_eq_top.mp un) z
      exact ⟨t,by rw [←Matrix.mulVec_mulVec,realEq];exact et⟩
    have nn:(N*M).det≠0:=isUnit_iff_ne_zero.mp ((N*M).isUnit_iff_isUnit_det.mp (Matrix.mulVec_surjective_iff_isUnit.mp onto))
    let h:=algebraMap ℝ ℂ
    have cv:(M.map h)=castOrders (atlasOrder c):=by ext i j;change (((atlasOrder c i j:ℝ):ℂ))=(atlasOrder c i j:ℂ);norm_cast
    rw [←cv,←Matrix.map_mul];change ((N*M).map h).det≠0
    exact (show h ((N*M).det)=((N*M).map h).det from h.map_det _ ) ▸ (map_ne_zero h).mpr nn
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
