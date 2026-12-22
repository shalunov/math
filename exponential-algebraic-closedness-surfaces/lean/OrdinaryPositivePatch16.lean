module
public import OrdinaryFlatCoverage16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16 Toric16.General16
variable {d:ℕ} {W:Set (Point (d+2))}
/-- An originally dominant selected regular flat really contains the
interior of a *positive* sheet for the actual physical weights, with the
very same two-dimensional quotient; positivity is not inherited from
another competing branch at a special point. -/
theorem Catalogue.positive_patch {L:Layout W d}(C:Catalogue L)(m:Model W d)(ih:Fin d)
    (A:Rows 2 (d+2))(hi:Indep A)(ne:(RegularFlat W A).Nonempty):
    ∃σ:Code C.walls,∃j∈L.jets,0<C.mass σ j ∧ j.range=(realRows A).ker ∧
       ∃v∈patch C.walls σ,j v∈RegularFlat W A:=by
  obtain ⟨x,rx⟩:=ne
  let H:=(realRows A).ker
  let p:=((realRows L.frame).comp H.subtype).toContinuousLinearMap
  have ⟨op,den⟩:=regular_open_dense C.walls C.reduced
  have dense:Dense (p ⁻¹' ({v|regular C.walls v}∩genericRates d)) :=
    (den.inter_of_isOpen_left (dense_genericRates d) op).preimage (p.isOpenMap (L.flat_onto A hi rx))
  let q:H:=⟨x,regular_ker A (subset_closure rx)⟩
  have tr:∀ᶠz:H in 𝓝 q,z.val∈RegularFlat W A:=by
    filter_upwards [continuous_subtype_val.continuousAt.tendsto (x:=q) |>.eventually (locally_full_flat rx)] with z hz
    exact hz z.2
  obtain ⟨z,⟨reg,gen⟩,zr⟩:=((mem_closure_iff_frequently.mp (dense q)).and_eventually tr).exists
  let v:=realRows L.frame z.val
  obtain ⟨j,jf,hit⟩:=L.covers z.val zr.1
  obtain ⟨U,hU⟩:=matching_exists m L.pos ih L.h L.C L.cp L.proper v gen
  have ts:=universal_support m L.pos ih L.h L.C L.cp L.proper v gen U hU
  obtain ⟨idx,eqi⟩:z.val∈range U:=ts ▸ ⟨zr.1,rfl⟩
  let σ:=label C.walls v
  have hpos:0<C.mass σ j:=by
    change 0<C.mass (label C.walls v) j;rw [C.counts v reg U hU j jf]
    exact Finset.card_pos.mpr ⟨idx,by simp only [Finset.mem_filter,Finset.mem_univ,true_and];exact eqi.trans hit.symm⟩
  have near:∀ᶠy in 𝓝 v,j y∈H:=by
    have lim:Tendsto j (𝓝 v) (𝓝 z.val):=by rw [←hit];exact j.continuous_of_finiteDimensional.continuousAt
    filter_upwards [lim.eventually zr.2,(patch_open _ _).mem_nhds (show v∈patch C.walls σ from ⟨reg,rfl⟩)] with y eq pc
    exact funext fun i=>(realRows_coord ..).trans (eq.mp (C.carrier_subset m ih σ j jf hpos ⟨y,subset_closure pc,rfl⟩) i)
  let T:=(realRows A).comp j
  have all:T.ker=⊤:=T.ker.eq_top_of_nonempty_interior' ⟨v,mem_interior_iff_mem_nhds.mpr near⟩
  have le:j.range≤H:=by rintro _ ⟨y,rfl⟩;exact (show y∈T.ker from all ▸ Submodule.mem_top)
  have inj:Function.Injective j:=fun a b eq=>(L.onto j jf a).symm.trans ((congrArg (realRows L.frame) eq).trans (L.onto j jf b))
  refine ⟨σ,j,jf,hpos,Submodule.eq_of_le_of_finrank_le le ?_,v,⟨reg,rfl⟩,hit ▸ zr⟩
  rw [LinearMap.finrank_range_of_inj inj,ker_dimension A hi];simp
end EAC.ResultI.StrictCone.Newton16
end
