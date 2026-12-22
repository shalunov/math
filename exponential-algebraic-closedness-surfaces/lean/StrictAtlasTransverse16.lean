module
public import StrictAtlasFan16
public import StrictLogarithmicJacobian15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n d:ℕ} {J:Type} [Fintype J] {W:Set (Point n)} {f:J→Vec n→ℂ}
theorem full_chart (fib:Model W d) (B:Finset (SignedChart W (marks f) d))
    (cov:compactify (Prod.snd '' W)⊆⋃c∈B,c.draw '' closedBall 0 c.rad) (N:Matrix (Fin d) (Fin n) ℝ)
    (U:Set (Space d)) (op:IsOpen U) (ne:U.Nonempty) (sp:U ⊆ N.mulVec '' Trop W):
    ∃c∈B,((N.map (algebraMap ℝ ℂ))*castOrders (atlasOrder c)).det≠0:=by
  classical
  let I:Type:={c:SignedChart W (marks f) d//c∈B}
  let H (i:I):=(N.mulVecLin.comp (realRows (atlasOrder i.val))).range
  have some:∃i:I,H i=⊤:=by
    by_contra! no
    obtain ⟨y,inU,avoid⟩:=(dense_iInter_of_isOpen (fun i:I=>(H i).closed_of_finiteDimensional.isOpen_compl) (fun i=>dense_compl_space _ (no i))).inter_open_nonempty U op ne
    obtain ⟨w,hw,ey⟩:=sp inU
    obtain ⟨c,cm,t,et⟩:=span_cover fib B cov w hw
    exact (mem_iInter.mp avoid ⟨c,cm⟩) ⟨t,by change N.mulVec (realRows _ t)=y;rw [et,ey]⟩
  obtain ⟨c,un⟩:=some
  let M:Matrix (Fin n) (Fin d) ℝ:=fun i j=>(atlasOrder c.val i j:ℝ)
  have realEq (x:Space d):M.mulVec x=realRows (atlasOrder c.val) x:=by funext i;rw [realRows_coord];rfl
  have onto:Function.Surjective (N*M).mulVec:=by
    intro z;obtain ⟨t,et⟩:=(LinearMap.range_eq_top.mp un) z
    exact ⟨t,by rw [←Matrix.mulVec_mulVec,realEq];exact et⟩
  have nn:(N*M).det≠0:=isUnit_iff_ne_zero.mp ((N*M).isUnit_iff_isUnit_det.mp (Matrix.mulVec_surjective_iff_isUnit.mp onto))
  refine ⟨c.val,c.property,?_⟩
  let h:=algebraMap ℝ ℂ
  have cv:(M.map h)=castOrders (atlasOrder c.val):=by ext i j;change (((atlasOrder c.val i j:ℝ):ℂ))=(atlasOrder c.val i j:ℂ);norm_cast
  rw [←cv,←Matrix.map_mul];change ((N*M).map h).det≠0
  exact (show h ((N*M).det)=((N*M).map h).det from h.map_det _ ) ▸ (map_ne_zero h).mpr nn

theorem chart_wedge (c:SignedChart W (marks f) d) (P:Matrix (Fin d) (Fin n) ℂ)
    (det:(P*castOrders (atlasOrder c)).det≠0):
    ∃t:Vec d,Torus t ∧t∈ball 0 (2*c.rad) ∧ c.orig t∈Prod.snd '' W ∧(∀j,f j (c.orig t)≠0) ∧
      invariantForm P (chartMonomial (atlasOrder c) (fun i=>c.unit (.inl i))) t axis≠0:=by
  classical
  let A:=atlasOrder c
  let H (i:Fin n):=c.unit (.inl i)
  have zz:(0:Vec d)∈ball 0 (2*c.rad):=mem_ball_self (by linarith [c.positive])
  have ma:=cornerJac_continuousAt A H (fun i=>(c.unit_at (.inl i) 0 zz).1) (fun i=>(c.unit_at (.inl i) 0 zz).2)
  have ct:Continuous (fun M:Matrix (Fin n) (Fin d) ℂ=>(P*M).det):=(continuous_const.matrix_mul continuous_id).matrix_det
  have dt:ContinuousAt (fun x:Vec d=>(P*cornerJac A H x).det) 0:=ct.continuousAt.comp ma
  have zne:(P*cornerJac A H 0).det≠0:=by rw [cornerJac_zero];exact det
  let T:= {v:Vec d|Torus v}
  letI:(𝓝[T] (0:Vec d)).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (Weighted15.dense_full_torus _ _)
  have ht0:∀ᶠt:Vec d in 𝓝[T] 0,Torus t:=self_mem_nhdsWithin
  have near:∀ᶠt:Vec d in 𝓝[T] 0,t∈ball 0 (2*c.rad):=mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds zz)
  obtain ⟨t,ht,inside,live⟩:=(ht0.and (near.and (mem_nhdsWithin_of_mem_nhds (dt.eventually_ne zne)))).exists
  have marked(j:J):f j (c.orig t)≠0:=by
    have ee:f j (c.orig t)=c.unit (.inr j) t*chi (c.order (.inr j)) t:=c.mark (.inr j) t inside ht
    rw [ee];exact mul_ne_zero (c.unit_at _ _ inside).2 (mon_torus (fun _:Fin 1=>c.order (.inr j)) ht 0)
  refine ⟨t,ht,inside,(c.genuine t inside ht).2,marked,fun annih=>live ?_⟩
  have e:=normalized_coefficient P A H id t ht (fun i=>(c.unit_at (.inl i) t inside).1) (fun i=>(c.unit_at (.inl i) t inside).2)
  simp only [id_eq,Matrix.submatrix_id_id] at e
  rw [←e,annih,mul_zero]
end EAC.ResultI.Phase15
end
