module
public import StrictPhysicalProductBase15
public import TropicalProjectionWalls15
public import StrictActualPurity15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Freeze15
open StrictInitial
variable {n h m:ℕ} {V W:Set (Point n)} {R:Point n→Prop}

theorem flat_generic (H:Rows h n) (B:Rows 2 n) (active:(RegularFlat W B).Nonempty)
    (onto:Function.Surjective (fun x:(realRows B).ker=>realRows H x.val)):
    ∃w∈Trop W,realRows H w∈genericRates h:=by
  obtain ⟨p,pt,near⟩:=active
  let L:=(realRows B).ker
  let P:=(realRows H).comp L.subtype
  obtain ⟨J,hJ⟩:=P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right (x:Fin h→ℝ):P (J x)=x:=LinearMap.congr_fun hJ x
  let q:L:=⟨p,funext fun i=>(realRows_coord B p i).trans (near.self_of_nhds.mp pt i)⟩
  let lift (v:Fin h→ℝ):L:=q+J (v-P q)
  have lc:Continuous lift:=continuous_const.add (J.toContinuousLinearMap.continuous.comp (continuous_id.sub continuous_const))
  have eq:lift (P q)=q:=by simp [lift]
  have top: Tendsto (fun v=>(lift v).val) (𝓝 (P q)) (𝓝 p):=by
    have ct:Tendsto (fun v=>(lift v).val) (𝓝 (P q)) (𝓝 (lift (P q)).val):=(continuous_subtype_val.comp lc).continuousAt
    simpa only [eq] using ct
  have trop:∀ᶠ v in 𝓝 (P q),(lift v).val∈Trop W:=by
    filter_upwards [top.eventually near] with v hit
    exact hit.mpr fun i=>(realRows_coord B _ i).symm.trans (congrFun (show realRows B (lift v).val=0 from (lift v).2) i)
  obtain ⟨v,good,vt⟩:=((mem_closure_iff_frequently.mp (dense_genericRates h (P q))).and_eventually trop).exists
  refine ⟨_,vt,?_⟩
  change P (q+J (v-P q))∈_
  rwa [map_add,right,add_sub_cancel]

theorem flat_character_rank (hc:ClosedG W) (H:Rows h n) (B:Rows 2 n)
    (active:(RegularFlat W B).Nonempty)
    (onto:Function.Surjective (fun x:(realRows B).ker=>realRows H x.val)):
    CharDim W H h:=by
  classical
  obtain ⟨w,tw,gen⟩:=flat_generic H B active onto
  refine ⟨Function.Embedding.refl _,?_⟩
  change Dominant W (fun p=>monMap H p.2)
  intro f pf vanish y
  obtain ⟨F,hF⟩:=as_polynomial pf
  by_contra bad
  have non:F≠0:=fun e=>bad (by rw [hF,e,map_zero])
  let J:=↥F.support
  have : Nonempty J:=(support_nonempty.mpr non).to_subtype
  let a (m:J):=rowCompose (exponent m.val) H
  have separate (i j:J) (ij:i≠j):wt (a i) w≠wt (a j) w:=by
    rw [show a i=rowCompose (exponent i.val) H from rfl,show a j=rowCompose (exponent j.val) H from rfl,
      rowCompose_wt,rowCompose_wt,←sub_ne_zero,←wt_sub]
    exact gen _ (different (Subtype.val_injective.ne ij))
  have inj:Function.Injective a:=fun i j he=>Classical.byContradiction fun ne=>separate i j ne (congrArg (fun r=>wt r w) he)
  have rel (p:Point n) (vp:p∈W):∑i:J,F.coeff i.val*chi (a i) p.2=0:=by
    have eq (i:J):chi (a i) p.2=∏j,monMap H p.2 j^(i.val j):=by
      let C:Rows 1 h:=fun _=>exponent i.val
      have v:=congrFun (mon_comp C H (hc.1 _ vp)) 0
      change chi (a i) p.2=chi (exponent i.val) (monMap H p.2) at v
      simpa [exponent,chi] using v
    simp only [eq]
    rw [Finset.sum_coe_sort F.support (fun i=>F.coeff i*∏j,monMap H p.2 j^(i j))]
    have v:=vanish p vp
    rwa [hF,MvPolynomial.eval_eq'] at v
  obtain ⟨i,j,ne,e⟩:=tropical_tie tw a inj (fun i:J=>F.coeff i.val) (fun i=>mem_support_iff.mp i.2) rel
  exact separate i j ne e

theorem exact_product_of_flat (surf:Surface V) (model:FiberModel V R W) (H:Rows h n) (B:Rows 2 n)
    (act:(RegularFlat W B).Nonempty) (onto:Function.Surjective (fun x:(realRows B).ker=>realRows H x.val)):
    actualBase V H=productBase (addClosure V) h:=
  exact_product surf model H (flat_character_rank model.closed H B act onto)

theorem base_of_affine_lift (H:Rows h n) (F:Point n→Vec ((n+h)+m))
    (coord:∀p∈V,Return14.firstBlock (F p)=mixedSlot H p):
    Return14.affineBase (a:=n+h) (hull (F '' V))=actualBase V H:=by
  apply Set.Subset.antisymm
  · intro x hx f pf van
    apply hx f pf
    rintro _ ⟨z,hz,rfl⟩
    apply hz (f ∘ Return14.firstBlock) (pf.comp _ (fun i=>Poly.x (i.castAdd m)))
    rintro _ ⟨p,vp,rfl⟩
    simp only [Function.comp_apply,coord p vp];exact van _ ⟨p,vp,rfl⟩
  · intro x hx f pf van
    apply hx f pf
    rintro _ ⟨p,vp,rfl⟩
    rw [←coord p vp]
    exact van _ ⟨F p,subset_hull _ ⟨p,vp,rfl⟩,rfl⟩
end EAC.ResultI.StrictCone.Freeze15
end
