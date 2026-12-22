module
public import WeightedContactRect16
@[expose] public section
noncomputable section
set_option maxHeartbeats 425000
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
open StrictCone StrictCone.Freeze15
variable {n:ℕ}{V:Set (Point n)}
theorem scores_near (w:WeightedContact V)(v:Fin 2→ℝ)(vb:v∈w.box){S:Set (Vec 2)}(sn:S∈𝓝 (imagCenter v)):
    ∃r:ℝ,0<r ∧ ∃C:ℝ,∀ε:ℝ,0<ε→ε≤r→∀x∈contactRect v r ε,
      x∈S ∩w.O ∧ (∀p,(lin (w.P.row p) (sheet w x)).re≤(lin (w.P.row w.i) (sheet w x)).re+C*ε) ∧
      (∀p,(lin (w.P.row p) (sheet w x)).re≤(lin (w.P.row w.j) (sheet w x)).re+C*ε) ∧
      (∀p,(lin (w.Q.row p) (sheet w x)).re≤(lin (w.Q.row w.l) (sheet w x)).re+C*ε) ∧
      (∀p,(lin (w.Q.row p) (sheet w x)).re≤(lin (w.Q.row w.r) (sheet w x)).re+C*ε):=by
  let J:=Fin w.P.m ⊕ Fin w.Q.m
  let a:J→Row n:=Sum.elim w.P.row w.Q.row
  let score:=fun x:Vec 2=>fun i:J=>(lin (a i) (sheet w x)).re
  have sm:ContDiffAt ℝ 1 score (imagCenter v):=by
    apply contDiffAt_pi.mpr;intro i;change ContDiffAt ℝ 1 (fun x=>(lin (a i) (sheet w x)).re) _
    have u:AnalyticAt ℂ (rowFormC (a i) ∘ sheet w) (imagCenter v):=((rowFormC _).analyticAt _).comp (sheet_analytic w (w.inside _ vb))
    simpa [comp_def] using Complex.reCLM.contDiff.contDiffAt.comp (imagCenter v) ((u.contDiffAt (n:=1)).restrict_scalars ℝ)
  obtain ⟨K,O,om,lip⟩:=sm.exists_lipschitzOnWith
  obtain ⟨b,bp,bs⟩:=Metric.mem_nhds_iff.mp (inter_mem sn (inter_mem (w.openO.mem_nhds (w.inside v vb)) om))
  obtain ⟨h,hp,hs⟩:=Metric.mem_nhds_iff.mp (w.openBox.mem_nhds vb)
  let r:=min (b/4) (h/2)
  have rp:0<r:=lt_min (by positivity) (by positivity)
  have rb:r≤b/4:=min_le_left ..;have rh:r≤h/2:=min_le_right ..
  refine ⟨r,rp,2*K,?_⟩
  intro ε ep er x hx
  let y:=fun j=>(x j).im
  obtain ⟨yv,xy,yz⟩:=rect_sides rp.le ep.le hx
  have sy:imagCenter y∈S∩(w.O∩O):=bs (show dist (imagCenter y) (imagCenter v)<b by change dist (imagCenter y) (imagCenter v)≤r at yz;linarith)
  have sx:x∈S∩(w.O∩O):=bs (show dist x (imagCenter v)<b by change dist x (imagCenter y)≤ε at xy;change dist (imagCenter y) (imagCenter v)≤r at yz;linarith [dist_triangle x (imagCenter y) (imagCenter v)])
  have yb:y∈w.box:=hs (show dist y v<h by change dist y v≤r at yv;linarith)
  have bd:=lip.dist_le_mul x sx.2.2 (imagCenter y) sy.2.2
  have bdy(i:J):|score x i-score (imagCenter y) i|≤(K:ℝ)*ε:=
    (le_trans (show |score x i-score (imagCenter y) i|≤dist (score x) (score (imagCenter y)) from by rw [dist_eq_norm];exact norm_le_pi_norm (score x-score (imagCenter y)) i)
    (bd.trans (mul_le_mul_of_nonneg_left xy K.coe_nonneg)))
  have tr(i j:J)(hj:score (imagCenter y) i≤score (imagCenter y) j):score x i≤score x j+(2*(K:ℝ))*ε:=by
    linarith [(abs_le.mp (bdy i)).2,(abs_le.mp (bdy j)).1]
  obtain ⟨_,tp,hp₁⟩:=w.first y yb
  obtain ⟨_,tq,hp₂⟩:=w.second y yb
  exact ⟨⟨sx.1,sx.2.1⟩,fun p=>tr (.inl p) (.inl w.i) (hp₁ p),fun p=>tr (.inl p) (.inl w.j) ((hp₁ p).trans_eq tp),
    fun p=>tr (.inr p) (.inr w.l) (hp₂ p),fun p=>tr (.inr p) (.inr w.r) ((hp₂ p).trans_eq tq)⟩
end EAC.ResultI.Weighted15.Fan
end
