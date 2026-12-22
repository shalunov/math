module
public import StrictActualGenericCuts16
public import StrictFullTrace14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.FlatSlice16
open Freeze15
variable {h n:ℕ} {K:Type} [Field K] [Algebra ℂ K] {W:Set (Point n)}

theorem flat_in_generic_closure (H:Rows h n) (A:Rows 2 n)
    (onto:Function.Surjective (fun x:(realRows A).ker=>realRows H x.val)):
    closure (RegularFlat W A) ⊆ closure (Trop W ∩ (realRows H) ⁻¹' genericRates h):=by
  apply closure_minimal _ isClosed_closure
  intro x rx
  let L:=(realRows A).ker
  let P:=((realRows H).comp L.subtype).toContinuousLinearMap
  have den:Dense (P ⁻¹' genericRates h):=(dense_genericRates h).preimage (P.isOpenMap onto)
  let q:L:=⟨x,(in_kernel_iff A x).mpr (rx.2.self_of_nhds.mp rx.1)⟩
  rw [Metric.mem_closure_iff]
  intro e ep
  have de:∀ᶠz:L in 𝓝 q,dist z.val x<e:=
    (continuous_subtype_val.continuousAt (x:=q)).tendsto.eventually (ball_mem_nhds x ep)
  have tr:∀ᶠz:L in 𝓝 q,z.val∈Trop W:=by
    filter_upwards [continuous_subtype_val.continuousAt.tendsto (x:=q) |>.eventually (locally_full_flat rx)] with z hz
    exact (hz z.property).1
  obtain ⟨z,ge,tt,di⟩:=((mem_closure_iff_frequently.mp (den q)).and_eventually (tr.and de)).exists
  exact ⟨z.val,⟨tt,ge⟩,by rwa [dist_comm]⟩

theorem perturb_boundary {I J:Type} [Fintype I] [Fintype J] [Nonempty I]
    (H:Rows h n) (w:WeightCone n) (orth:realRows H w=0)
    (T:Set (WeightCone n)) (near:w∈closure (T ∩ (realRows H) ⁻¹' genericRates h))
    (a:I→(Fin h→₀ℕ)) (ai:Function.Injective a) (b:J→Row n) (neg:∀j,wt (b j) w<0):
    ∃v∈T,∃i:I,(∀j,j≠i→wt (expRow H (a j)) v<wt (expRow H (a i)) v) ∧
      ∀j:J,wt (b j) v<wt (expRow H (a i)) v:=by
  classical
  have gap (i:I) (j:J):∀ᶠv in 𝓝 w,wt (b j) v<wt (expRow H (a i)) v:=by
    have c (q:Row n):Continuous (fun x:WeightCone n=>wt q x):=by unfold wt;fun_prop
    apply (c _).continuousAt.tendsto.eventually_lt (c _).continuousAt.tendsto
    rw [expRow_eq,rowCompose_wt];change wt _ w < wt _ (realRows H w)
    rw [orth];simpa [wt] using neg j
  obtain ⟨v,⟨vt,vg⟩,g⟩:=((mem_closure_iff_frequently.mp near).and_eventually
    (eventually_all.mpr (fun i=>eventually_all.mpr (gap i)))).exists
  have inj:Function.Injective (fun i:I=>wt (expRow H (a i)) v):=by
    intro i j eq;by_contra ne
    apply vg (exponent (a i)-exponent (a j)) (different (ai.ne ne));rw [wt_sub]
    simpa [expRow_eq,rowCompose_wt] using sub_eq_zero.mpr eq
  obtain ⟨i,_,great⟩:=Finset.univ.exists_max_image (fun i:I=>wt (expRow H (a i)) v) Finset.univ_nonempty
  exact ⟨v,vt,i,fun j ne=>lt_of_le_of_ne (great j (Finset.mem_univ _)) (inj.ne ne),g i⟩
theorem boundary_persistence (t:CharacterValue K n) (H:Rows h n) (w:WeightCone n) (orth:realRows H w=0)
    (patch:w∈closure (TropAt ℂ t ∩ (realRows H) ⁻¹' genericRates h)):
    w∈TropAt (IntermediateField.adjoin ℂ (range (fun j=>t.val (H j)))) t:=by
  classical
  apply (tropAt_iff_negative t w).mpr
  intro bad
  obtain ⟨P,live,zero⟩:=clear_constant_field t H w orth bad
  obtain ⟨f,fe⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp zero
  let I:=↥P.support
  let J:=↥f.support
  have pn:P≠0:=fun e=>live (by rw [e];exact map_zero _)
  haveI:Nonempty I:=(support_nonempty.mpr pn).to_subtype
  let a (i:I):=i.val
  let b (j:J):Row n:=j.val.val
  obtain ⟨v,tv,i,best,other⟩:=perturb_boundary H w orth (TropAt ℂ t) patch a Subtype.val_injective b (fun j=>j.val.property)
  let row:I⊕J→Row n:=Sum.elim (fun i=>expRow H (a i)) b
  let coeff:I⊕J→ℂ:=Sum.elim (fun i=>P.coeff (a i)) (fun j=> -f j.val)
  have right:(∑j:J,algebraMap ℂ K (f j.val)*t.val (b j))=bank t H P:=by
    rw [Finset.sum_coe_sort f.support (fun k=>algebraMap ℂ K (f k)*t.val k.val)]
    simpa only [Finsupp.sum,Algebra.smul_def] using fe
  have rel:(∑q,algebraMap ℂ K (coeff q)*t.val (row q))=0:=by
    rw [Fintype.sum_sum_type]
    simp only [coeff,row,Sum.elim_inl,Sum.elim_inr,map_neg,neg_mul,Finset.sum_neg_distrib]
    change (∑i:I,algebraMap ℂ K (P.coeff i.val)*t.val (expRow H i.val)) + -_ =0
    rw [←expand_bank,right,add_neg_cancel]
  exact tropical_peak t v tv row coeff rel (.inl i) (mem_support_iff.mp i.property) (by
    rintro (j|j) ne
    · exact best j (fun eq=>ne (congrArg Sum.inl eq))
    · exact other j)
end EAC.ResultI.StrictCone.FlatSlice16
end
