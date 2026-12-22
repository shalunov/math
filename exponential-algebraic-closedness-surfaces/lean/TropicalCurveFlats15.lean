module
public import TropicalRelativeCurve15
@[expose] public section
noncomputable section
open Set Matrix Module
namespace EAC.ResultI.StrictCone
variable {n k : ℕ} {V W:Set (Point (k+3))} {R:Point (k+3) → Prop}

theorem ray_patch {Z:Set (Point n)} {u:WeightCone n} (hu:u∈Trop Z) (nz:u≠0):
    ∃ U : Set (ℝ ∙ u),IsOpen U ∧ U.Nonempty ∧ ∀ x∈U, (x:WeightCone n)∈Trop Z := by
  obtain ⟨i,hi⟩:∃ i,u i≠0:=by by_contra! h;exact nz (funext h)
  let U:Set (ℝ ∙ u):={x|0<x.val i / u i}
  have cv:Continuous (fun x:(ℝ ∙ u)=>x.val i / u i):=((continuous_apply i).comp continuous_subtype_val).div_const _
  refine ⟨U,isOpen_lt continuous_const cv,⟨⟨u,Submodule.mem_span_singleton_self _⟩,?_⟩,?_⟩
  · change 0 < u i/u i;simp [hi]
  · intro x hx
    obtain ⟨t,eq⟩:=Submodule.mem_span_singleton.mp x.2
    change 0<x.val i/u i at hx
    rw [←eq,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hi] at hx
    rw [←eq];exact trop_smul hu hx.le

/-- Two real rank-one strata of the very same relative curve lift to
distinct ambient P-dominating regular flats. Their common kernel within
ker P is zero, and they possess a common integral conormal modulo P. -/
theorem two_curve_flats (fib:FiberModel V R W) (P:Rows k (k+3)) (pi:Indep P)
    (dom:Dominant W (fun p=>monMap P p.2)):
    ∃ A B:Rows 2 (k+3), Indep A ∧ (RegularFlat W A).Nonempty ∧
      Indep B ∧ (RegularFlat W B).Nonempty ∧ RelativeConormal P A B ∧
      ∀ x∈(realRows P).ker,x∈(realRows A).ker → x∈(realRows B).ker → x=0 := by
  classical
  apply with_generic fib.irred
  intro K _ _ _ q hq
  let t:=genericCharacter fib.closed hq
  let J:=IntermediateField.adjoin ℂ (range (fun i=>t.val (P i)))
  obtain ⟨Z,c,zc,zi,_,fix,equal,ranks⟩:=simultaneous_character_fibre fib.closed hq P dom
  obtain ⟨low,high,proj⟩:=fibre_curve_dimensions fib hq P ranks
  obtain ⟨u,hu,nu,v,hv,sep⟩:=two_relative_rays zc zi low high proj
  have nv:v≠0:=by intro zz;apply sep;exact ⟨0,by simp [zz]⟩
  have lift (w:WeightCone (k+3)) (hw:w∈Trop Z) (nw:w≠0):
      ∃A:Rows 2 (k+3), Indep A ∧ (RegularFlat W A).Nonempty ∧
        Function.Surjective (fun z:(realRows A).ker=>realRows P z.val) ∧
        (realRows A).ker⊓(realRows P).ker=ℝ ∙ w := by
    obtain ⟨U,op,non,patch⟩:=ray_patch hw nw
    apply lift_relative_facet (d:=k+1) fib hq P pi dom J (fun i=>IntermediateField.subset_adjoin ℂ _ (mem_range_self i)) _ ?_ ?_ U op non
    · intro x hx;exact equal ▸ patch x hx
    · rw [finrank_span_singleton nw,Nat.add_comm]
    · apply (Submodule.span_singleton_le_iff_mem ..).mpr
      funext i;rw [realRows_coord]
      exact (constant_iff_trop_annihilator zc zi high (P i)).mp ⟨c i,fun p hp=>congrFun (fix p hp) i⟩ w hw
  obtain ⟨A,ai,ar,ao,af⟩:=lift u hu nu
  obtain ⟨B,bi,br,bo,bf⟩:=lift v hv nv
  have dimP:finrank ℝ (realRows P).ker=3:=by
    have hh:=(realRows P).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (real_rank P pi)] at hh;simp at hh;omega
  refine ⟨A,B,ai,ar,bi,br,conormal_of_relative_neighbors P A B ai bi ao bo ?_,?_⟩
  · rw [af,bf];intro all
    have l:=Submodule.finrank_mono all
    have h:=Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ u) (ℝ ∙ v)
    rw [dimP] at l
    rw [finrank_span_singleton nu,finrank_span_singleton nv] at h
    omega
  · intro x px ax bx
    obtain ⟨a,ea⟩:=Submodule.mem_span_singleton.mp (af ▸ (show x∈(realRows A).ker⊓(realRows P).ker from ⟨ax,px⟩))
    obtain ⟨b,eb⟩:=Submodule.mem_span_singleton.mp (bf ▸ (show x∈(realRows B).ker⊓(realRows P).ker from ⟨bx,px⟩))
    by_cases bz:b=0
    · simpa [bz] using eb.symm
    · exfalso;apply sep
      refine ⟨b⁻¹*a,?_⟩
      rw [mul_smul,ea,←eb,inv_smul_smul₀ bz]

end EAC.ResultI.StrictCone
end
