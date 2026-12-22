module
public import OrdinaryCatalogueBalance16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16 Toric16.General16
variable {n d e:ℕ} {W:Set (Point n)}
theorem patch_open (H:Finset (Cut d)) (σ:Code H):IsOpen (patch H σ):=by
  rw [isOpen_iff_mem_nhds];intro x hx
  have each (j:↥H):∀ᶠ y in 𝓝 x,j.val y≠0 ∧ label H y j=σ j:=by
    have ct:=j.val.continuous_of_finiteDimensional.continuousAt (x:=x)
    have ex:=congrFun hx.2 j
    rcases lt_or_gt_of_ne (hx.1 j j.2) with l|r
    · filter_upwards [ct.eventually_lt_const l] with y hy
      exact ⟨hy.ne,by simpa [label,l.not_gt,hy.not_gt] using ex⟩
    filter_upwards [ct.eventually_const_lt r] with y hy
    exact ⟨hy.ne',by simpa [label,r,hy] using ex⟩
  filter_upwards [eventually_all.mpr each] with y hy
  exact ⟨fun a ha=>(hy ⟨a,ha⟩).1,funext fun j=>(hy j).2⟩

theorem Catalogue.carrier_subset {L:Layout W d}(C:Catalogue L)(m:Model W e)(ih:Fin d)
    (σ:Code C.walls)(j:Branch d n)(jf:j∈L.jets)(pos:0<C.mass σ j):
    j '' closure (patch C.walls σ) ⊆ Trop W:=by
  rintro _ ⟨x,hx,rfl⟩
  have cl:IsClosed (j ⁻¹' Trop W):=(closed_trop W).preimage j.continuous_of_finiteDimensional
  apply closure_minimal _ cl hx
  intro z hz
  refine closure_minimal (s:=patch C.walls σ∩genericRates d) ?_ cl ?_
  · intro v hv;obtain ⟨U,hU⟩:=matching_exists m L.pos ih L.h L.C L.cp L.proper v hv.2
    have ct:=C.counts v hv.1.1 U hU j jf
    rw [hv.1.2] at ct
    obtain ⟨i,yes⟩:=Finset.card_pos.mp (ct ▸ pos)
    change j v∈Trop W; have eq:U i=j v:=by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using yes
    rw [←eq];exact (hU.2 i).1
  exact mem_closure_iff_frequently.mpr <|
    ((mem_closure_iff_frequently.mp (dense_genericRates d z)).and_eventually ((patch_open _ _).mem_nhds hz)).mono fun _ p=>⟨p.2,p.1⟩

theorem Layout.flat_onto {W:Set (Point (d+2))}(L:Layout W d)(A:Rows 2 (d+2))(hi:Indep A)
    {x:WeightCone (d+2)}(hx:x∈RegularFlat W A):
    Function.Surjective ((realRows L.frame).comp (realRows A).ker.subtype):=by
  let H:=(realRows A).ker
  let p: H →ₗ[ℝ] WeightCone d := (realRows L.frame).comp H.subtype
  let F:=fun j:↥L.jets=>j.val.comp p-H.subtype
  let q:H:=⟨x,regular_ker A (subset_closure hx)⟩
  have tr:∀ᶠz:H in 𝓝 q,z.val∈Trop W:=by
    filter_upwards [continuous_subtype_val.continuousAt.tendsto (x:=q) |>.eventually (locally_full_flat hx)] with z hz
    exact (hz z.property).1
  have some:∃j:↥L.jets,F j=0:=by
    by_contra! bad
    have den (a:↥L.jets):Dense (((F a).ker:Set H)ᶜ):=by
      rw [← interior_eq_empty_iff_dense_compl];apply not_nonempty_iff_eq_empty.mp
      exact fun h=>bad a (LinearMap.ker_eq_top.mp ((F a).ker.eq_top_of_nonempty_interior' h))
    have ds:=dense_iInter_of_isOpen (fun a:↥L.jets=>(F a).ker.closed_of_finiteDimensional.isOpen_compl) den
    obtain ⟨z,hz,yes⟩:=((mem_closure_iff_frequently.mp (ds q)).and_eventually tr).exists
    obtain ⟨j,jf,eq⟩:=L.covers z.val yes
    exact mem_iInter.mp hz ⟨j,jf⟩ (by change j (realRows L.frame z.val)-z.val=0;exact sub_eq_zero.mpr eq)
  obtain ⟨j,zero⟩:=some
  have one:Function.Injective p:=(injective_iff_map_eq_zero _).mpr fun z h=>by
    have k:=LinearMap.congr_fun zero z
    change j.val (p z)-z.val=0 at k
    apply Subtype.ext;simpa [h] using k
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [show ((realRows L.frame).comp H.subtype)=p from rfl,LinearMap.finrank_range_of_inj one,show finrank ℝ H=d from ker_dimension A hi];simp))
end EAC.ResultI.StrictCone.Newton16
end
