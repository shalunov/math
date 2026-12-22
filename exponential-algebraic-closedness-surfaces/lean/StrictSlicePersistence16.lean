module
public import StrictSlicePeak16
public import StrictProjectionProduct15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.FlatSlice16
open Freeze15
variable {h n:ℕ} {K:Type} [Field K] [Algebra ℂ K]

/-- Displace within the ORIGINAL flat, retaining its open tropical patch.
This separates all terms of a nonzero coefficient in H while preserving every
fixed strict gap to negative ambient monomials. -/
theorem perturb_finite {I J:Type} [Fintype I] [Fintype J] [Nonempty I]
    (H:Rows h n) (w:WeightCone n) (L:Submodule ℝ (WeightCone n))
    (inL:w∈L) (orth:realRows H w=0)
    (onto:Function.Surjective (fun x:L=>realRows H x.val))
    (T:Set (WeightCone n)) (patch:∀ᶠz in 𝓝 w,z∈L→z∈T)
    (a:I→(Fin h→₀ℕ)) (ai:Function.Injective a) (b:J→Row n) (neg:∀j,wt (b j) w<0):
    ∃v∈T,∃i:I,(∀j,j≠i→wt (expRow H (a j)) v<wt (expRow H (a i)) v) ∧
      ∀j:J,wt (b j) v<wt (expRow H (a i)) v:=by
  classical
  obtain ⟨γ,gen⟩:=(dense_genericRates h).nonempty
  obtain ⟨u,hu⟩:=onto γ
  change realRows H u.val=γ at hu
  let r (e:ℝ):=w+e • u.val
  have ru (e:ℝ):r e∈L:=L.add_mem inL (L.smul_mem e u.property)
  have rr:Tendsto r (𝓝 0) (𝓝 w):=by
    have ct:Continuous r:=continuous_const.add (continuous_id.smul continuous_const)
    simpa only [r,zero_smul,add_zero] using (ct.continuousAt.tendsto (x:=0))
  have weights (p:Fin h→₀ℕ) (e:ℝ):wt (expRow H p) (r e)=e*wt (exponent p) γ:=by
    rw [expRow_eq,rowCompose_wt];change wt _ (realRows H (w+e • u.val))=_
    rw [map_add,map_smul,orth,zero_add,hu,wt_smul]
  have inj:Function.Injective (fun i:I=>wt (exponent (a i)) γ):=by
    intro i j eq;by_contra dif
    apply gen (exponent (a i)-exponent (a j)) (different (ai.ne dif))
    rw [wt_sub];exact sub_eq_zero.mpr eq
  obtain ⟨i,_,great⟩:=Finset.univ.exists_max_image (fun j:I=>wt (exponent (a j)) γ) Finset.univ_nonempty
  have low (j:J):∀ᶠe in 𝓝 (0:ℝ),wt (b j) (r e)<wt (expRow H (a i)) (r e):=by
    have c (q:Row n):Continuous (fun x:WeightCone n=>wt q x):=by unfold wt;fun_prop
    apply Filter.Tendsto.eventually_lt ((c _).continuousAt.tendsto.comp rr) ((c _).continuousAt.tendsto.comp rr)
    have e:wt (expRow H (a i)) w=0:=by simpa [r] using weights (a i) 0
    rw [e];exact neg _
  have near:∀ᶠe in 𝓝 (0:ℝ),r e∈T ∧ ∀j:J,wt (b j) (r e)<wt (expRow H (a i)) (r e):=
    ((rr.eventually patch).mono (fun e h=>h (ru e))).and (eventually_all.mpr low)
  obtain ⟨e,⟨et,all⟩,ep⟩:=((near.filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  refine ⟨r e,et,i,fun j ne=>?_,all⟩
  rw [weights,weights];exact mul_lt_mul_of_pos_left (lt_of_le_of_ne (great j (Finset.mem_univ _)) (inj.ne ne)) ep

theorem persistence (t:CharacterValue K n) (H:Rows h n) (w:WeightCone n) (L:Submodule ℝ (WeightCone n))
    (inL:w∈L) (orth:realRows H w=0) (onto:Function.Surjective (fun x:L=>realRows H x.val))
    (patch:∀ᶠz in 𝓝 w,z∈L→z∈TropAt ℂ t):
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
  obtain ⟨v,tv,i,best,other⟩:=perturb_finite H w L inL orth onto (TropAt ℂ t) patch a Subtype.val_injective b (fun j=>j.val.property)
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
