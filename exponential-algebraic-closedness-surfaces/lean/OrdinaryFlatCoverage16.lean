module
public import OrdinaryCatalogueSupport16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16 Toric16.General16
variable {n d e:ℕ} {W:Set (Point n)}
theorem regular_open_dense (H:Finset (Cut d))(red:0∉H):
    IsOpen {v|regular H v} ∧ Dense {v|regular H v}:=by
  have eq:{v|regular H v}=⋂j:↥H,((j.val.ker:Set (WeightCone d))ᶜ):=by ext v;simp [regular]
  rw [eq]
  have ops(j:↥H):IsOpen ((j.val.ker:Set (WeightCone d))ᶜ):=j.val.ker.closed_of_finiteDimensional.isOpen_compl
  refine ⟨isOpen_iInter_of_finite ops,dense_iInter_of_isOpen ops fun j=>?_⟩
  rw [←interior_eq_empty_iff_dense_compl];apply not_nonempty_iff_eq_empty.mp;intro h
  exact red (LinearMap.ker_eq_top.mp (j.val.ker.eq_top_of_nonempty_interior' h) ▸ j.2)

def Catalogue.support {L:Layout W d}(C:Catalogue L):Set (WeightCone n):=
   ⋃σ:Code C.walls,⋃j:↥L.jets, if 0<C.mass σ j.val then j.val '' closure (patch C.walls σ) else ∅

theorem Catalogue.mem_support {L:Layout W d}(C:Catalogue L)(z:WeightCone n):z∈C.support ↔
    ∃σ:Code C.walls,∃j∈L.jets,0<C.mass σ j ∧ z∈j '' closure (patch C.walls σ):=by
  simp only [support,mem_iUnion,Subtype.exists]
  constructor
  · rintro ⟨σ,j,jf,hj⟩;by_cases p:0<C.mass σ j
    · exact ⟨σ,j,jf,p,by simpa [p] using hj⟩
    · simp [p] at hj
  rintro ⟨σ,j,jf,p,h⟩;exact ⟨σ,j,jf,by simpa [p] using h⟩

theorem Catalogue.support_closed {L:Layout W d}(C:Catalogue L):IsClosed C.support:=by
  apply isClosed_iUnion_of_finite;intro σ
  apply isClosed_iUnion_of_finite;intro j
  split_ifs with pos
  · let p:=realRows L.frame
    have eq:j.val '' closure (patch C.walls σ) =
       {z|j.val (p z)=z} ∩ p ⁻¹' closure (patch C.walls σ):=by
      ext v;constructor
      · rintro ⟨w,hw,rfl⟩;simp [p,L.onto j j.2,hw]
      rintro ⟨eq,hw⟩;exact ⟨_,hw,eq⟩
    rw [eq];exact (isClosed_eq (j.val.continuous_of_finiteDimensional.comp p.continuous_of_finiteDimensional) continuous_id).inter (isClosed_closure.preimage p.continuous_of_finiteDimensional)
  exact isClosed_empty

theorem Catalogue.covers_regular {W:Set (Point (d+2))}{L:Layout W d}(C:Catalogue L)(m:Model W e)(ih:Fin d)(A:Rows 2 (d+2))(hi:Indep A):
    closure (RegularFlat W A)⊆C.support:=by
  apply closure_minimal _ C.support_closed
  intro x rx
  let H:=(realRows A).ker
  let p:=((realRows L.frame).comp H.subtype).toContinuousLinearMap
  have ⟨op,den⟩:=regular_open_dense C.walls C.reduced
  have dense:Dense (p ⁻¹' ({v|regular C.walls v}∩genericRates d)) :=
    (den.inter_of_isOpen_left (dense_genericRates d) op).preimage (p.isOpenMap (L.flat_onto A hi rx))
  let q:H:=⟨x,regular_ker A (subset_closure rx)⟩
  have tr:∀ᶠz:H in 𝓝 q,z.val∈Trop W:=by
    filter_upwards [continuous_subtype_val.continuousAt.tendsto (x:=q) |>.eventually (locally_full_flat rx)] with z hz
    exact (hz z.property).1
  have near:∃ᶠz:H in 𝓝 q,z.val∈C.support:=by
    apply ((mem_closure_iff_frequently.mp (dense q)).and_eventually tr).mono
    rintro z ⟨⟨reg,gen⟩,zt⟩
    obtain ⟨j,jf,eq⟩:=L.covers z.val zt
    let v:=realRows L.frame z.val
    obtain ⟨U,hU⟩:=matching_exists m L.pos ih L.h L.C L.cp L.proper v gen
    have ts:=universal_support m L.pos ih L.h L.C L.cp L.proper v gen U hU
    obtain ⟨i,eqi⟩:z.val∈range U:=ts ▸ ⟨zt,rfl⟩
    rw [C.mem_support]
    refine ⟨label C.walls v,j,jf,?_,v,subset_closure ⟨reg,rfl⟩,eq⟩
    rw [C.counts v reg U hU j jf]
    exact Finset.card_pos.mpr ⟨i,by simp only [Finset.mem_filter,Finset.mem_univ,true_and];exact eqi.trans eq.symm⟩
  exact (C.support_closed.preimage continuous_subtype_val).mem_of_frequently_of_tendsto near tendsto_id
end EAC.ResultI.StrictCone.Newton16
end
