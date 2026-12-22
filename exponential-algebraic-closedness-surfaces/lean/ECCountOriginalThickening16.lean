module
public import ECCountOriginalDefect16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.OrdLift16 StrictCone.Freeze15 StrictCone.Freeze15.Rows Return14
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}{L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}
variable (F:ResidualFrame L B)
set_option backward.isDefEq.respectTransparency false in
theorem rows_analytic (c:Vec (n-B.h))(a:ℝ)(p:Point n)(tor:Torus p.2):
    AnalyticAt ℂ (rowH (B:=B)) p ∧ AnalyticAt ℂ (rowR F c) p ∧ AnalyticAt ℂ (rowD F c a) p:=by
  classical
  have am {k:ℕ}(H:Rows k n):AnalyticAt ℂ (fun p:Point n=>monMap H p.2) p:=
    analyticAt_pi_iff.mpr (fun j=>(analytic_monMap_at H j _ tor).comp ((ContinuousLinearMap.snd ℂ (Vec n) (Vec n)).analyticAt p))
  have ae {k:ℕ}(H:Rows k n):AnalyticAt ℂ (fun p:Point n=>expo (addMap H p.1)) p:=by
    let M:Point n→L[ℂ]Vec k:=(integralRows H).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℂ (Vec n) (Vec n))
    have eq:(fun p:Point n=>addMap H p.1)=M:=funext (fun y=>(integralRows_apply H y.1).symm)
    change AnalyticAt ℂ (expo ∘ (fun y:Point n=>addMap H y.1)) p;rw [eq];exact (expo_analytic _).comp (M.analyticAt p)
  have ah:AnalyticAt ℂ (rowH (B:=B)) p:=(am B.L).sub (ae B.L)
  have ar:AnalyticAt ℂ (rowR F c) p:=analyticAt_pi_iff.mpr (fun j=>analyticAt_const.mul (analyticAt_pi_iff.mp ((am F.S).sub (ae F.S)) j))
  have aa:AnalyticAt ℂ (fun q=>(a:ℂ) • rowH (B:=B) q) p:=(((a:ℂ) • ContinuousLinearMap.id ℂ (Vec B.h)).analyticAt _).comp ah
  refine ⟨ah,ar,analyticAt_pi_iff.mpr (fun i=>?_)⟩
  by_cases h:i∈B.I
  · simpa only [rowD,packRows,dif_pos h] using (analyticAt_pi_iff.mp aa (B.enum.symm ⟨i,h⟩))
  · simpa only [rowD,packRows,dif_neg h] using analyticAt_pi_iff.mp ar (B.remEnum.symm ⟨i,h⟩)
theorem lift_slice {f:(Coord n→ℂ)→ℂ}(pf:Poly f)(cv:ClosedG V)(c:Vec (n-B.h))(K:Set (Point n))(kc:IsCompact K)
    (sub:K⊆fixedSlice (B:=B))(good:∀p∈K,f (coords p)≠0)(δ:ℝ)(dp:0<δ)
    (edge:∀p∈K,‖rowR F c p‖≤δ→K∈𝓝[fixedSlice (B:=B)] p):
    ∃C:Set (Point n),IsCompact C ∧C⊆V ∧K⊆C ∧(∀p∈C,f (coords p)≠0) ∧∃a:ℝ,0<a∧
      ∀p∈C,C∉𝓝[V] p→δ≤‖rowD F c a p‖:=by
  letI:LocallyCompactSpace V:=(locally_closed_original cv).locallyCompactSpace
  let Q:Set V:=Subtype.val ⁻¹' K
  have subs:K⊆V:=fun _ hp=>(sub hp).1
  have qs:Subtype.val '' Q=K:=image_preimage_eq_of_subset (by rw [Subtype.range_coe];exact subs)
  have qk:IsCompact Q:=Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (qs ▸ kc)
  let H:=rowH (B:=B)∘(Subtype.val:V→Point n)
  let r:=rowR F c∘(Subtype.val:V→Point n)
  have contH:Continuous H:=continuous_iff_continuousAt.mpr (fun p=>((rows_analytic F c 0 p.val (cv.1 _ p.property)).1.continuousAt.comp continuous_subtype_val.continuousAt))
  have contr:Continuous r:=continuous_iff_continuousAt.mpr (fun p=>((rows_analytic F c 0 p.val (cv.1 _ p.property)).2.1.continuousAt.comp continuous_subtype_val.continuousAt))
  let O:Set V:={p|f (coords p.val)≠0}
  have op:IsOpen O:=isOpen_ne_fun ((point_poly_cont pf).comp continuous_subtype_val) continuous_const
  have eqS:H ⁻¹' ({0}:Set (Vec B.h))=Subtype.val ⁻¹' fixedSlice (B:=B):=by ext p;exact (sub_eq_zero (a:=monMap B.L p.val.2) (b:=hVal (B:=B) p.val.1)).trans (and_iff_right p.property).symm
  obtain ⟨A,ac,qa,ao,a,ap,gap⟩:=thicken_slice H r contH contr Q O qk (fun p h=>sub_eq_zero.mpr (sub h).2) op (fun p h=>good _ h) δ dp (fun p hp low=>by
    rw [eqS]
    exact (continuous_subtype_val.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun _ h=>h)).eventually (edge _ hp low))
  refine ⟨Subtype.val '' A,ac.image continuous_subtype_val,fun _ ⟨p,_,e⟩=>e ▸ p.property,?_,fun _ ⟨p,pa,e⟩=>e ▸ ao pa,a,ap,?_⟩
  · intro p pk;let q:V:=⟨p,(sub pk).1⟩;exact ⟨q,interior_subset (qa (show q∈Q from pk)),rfl⟩
  rintro _ ⟨p,pa,rfl⟩ out
  rw [rowD_norm _ _ _ ap.le]
  apply gap p pa;intro inside;apply out
  rw [←map_nhds_subtype_val p,Filter.mem_map]
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp inside) (fun q qa=>⟨q,qa,rfl⟩)
end EAC.ResultI.Phase15
end


