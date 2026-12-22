module
public import StrictDivisorFibre16
public import StrictRegularTop14
public import StrictTropFlatCover14
@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Star16
variable {n d m:ℕ} {W Y:Set (Point n)}

theorem line_plane {S:Finset (Submodule ℝ (WeightCone n))} {u v:WeightCone n}
    (inc:∀ᶠ t:ℝ in atTop,∃L∈S,t•u+v∈L):∃L∈S,u∈L ∧ v∈L:=by
  let F:=Ultrafilter.of (atTop:Filter ℝ)
  have up:(F:Filter ℝ)≤atTop:=Ultrafilter.of_le _
  obtain ⟨L,hL,h⟩:=(F.eventually_exists_mem_iff S.finite_toSet).mp (inc.filter_mono up)
  obtain ⟨x,hx⟩:=h.exists
  obtain ⟨y,hy,xy⟩:=(h.and ((eventually_gt_atTop x).filter_mono up)).exists
  have hu:(y-x)•u∈L:=by rw [sub_smul]; simpa using L.sub_mem hy hx
  have nz:y-x≠0:=(sub_pos.mpr xy).ne'
  have uL:u∈L:=by simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul] using L.smul_mem (y-x)⁻¹ hu
  exact ⟨L,hL,uL,by simpa using L.sub_mem hx (L.smul_mem x uL)⟩

/-- A torus slice of a genuine initial degeneration, transverse to its scaling
direction, loses at least one dimension. Proof via actual fan sections, not
an assumption on resolution dimensions. -/
theorem rank_drop (a:WeightCone n) (j:Fin n) (aj:a j≠0)
    (S:Finset (Submodule ℝ (WeightCone n))) (rank:∀L∈S,finrank ℝ L≤d)
    (cover:∀x∈Trop W,∃L∈S,x∈L)
    (star:∀w∈Trop Y,∀ᶠ t:ℝ in atTop,t•a+w∈Trop W)
    (flat:∀w∈Trop Y,w j=0) (yc:ClosedG Y) (yi:Irred Y)
    (low:AtLeast Y Prod.snd m) (high:¬AtLeast Y Prod.snd (m+1)):m<d:=by
  classical
  obtain ⟨s,dom⟩:=low
  let f:=coordinateProjection s
  have onto:=tropical_projection_surjective yc yi high s dom
  let I:Type:={L:↥S//a∈L.val}
  letI:Fintype I:=Fintype.ofFinite _
  let C:=LinearMap.ker (LinearMap.proj (R:=ℝ) (φ:=fun _:Fin n=>ℝ) j)
  let P (i:I):=(i.val.val⊓C).map f
  by_contra! bad
  have thin (i:I):P i≠⊤:=by
    have lt : (i.val.val ⊓ C) < i.val.val :=lt_of_le_of_ne inf_le_left (by
      intro same
      have am:a∈i.val.val⊓C:=same.symm ▸ i.2
      exact aj am.2)
    have dim:=Submodule.finrank_lt_finrank_of_lt lt
    intro top
    have small:=Submodule.finrank_map_le f (i.val.val⊓C)
    change finrank ℝ (P i)≤_ at small
    rw [top] at small
    simp only [finrank_top,finrank_pi,Fintype.card_fin] at small
    have bound:=rank _ i.val.property
    exact (not_lt_of_ge bad) ((lt_of_le_of_lt small dim).trans_le bound)
  have dense (i:I):Dense ((P i:Set (WeightCone m))ᶜ):=by
    rw [←interior_eq_empty_iff_dense_compl];exact not_nonempty_iff_eq_empty.mp (fun h=>thin i ((P i).eq_top_of_nonempty_interior' h))
  have good:Dense (⋂i:I,(P i:Set (WeightCone m))ᶜ):=dense_iInter_of_isOpen (fun i=>(P i).closed_of_finiteDimensional.isOpen_compl) dense
  obtain ⟨v,avoid⟩:=good.nonempty
  obtain ⟨w,hw,ev⟩:=show v∈coordinateProjection s '' Trop Y from onto ▸ mem_univ v
  obtain ⟨L,ls,am,wm⟩:=line_plane ((star w hw).mono (fun t ht=>cover _ ht))
  let i:I:=⟨⟨L,ls⟩,am⟩
  exact (mem_iInter.mp avoid i) (show v∈P i from ⟨w,⟨wm,flat _ hw⟩,ev⟩)

theorem codim_cover {W:Set (Point (d+2))} (hd:¬AtLeast W Prod.snd (d+1)):
    ∃S:Finset (Submodule ℝ (WeightCone (d+2))), (∀L∈S,finrank ℝ L≤d) ∧ ∀w∈Trop W,∃L∈S,w∈L:=by
  classical
  obtain ⟨T,ind,co⟩:=tropical_flat_cover hd
  refine ⟨T.image (fun A=>(realRows A).ker),?_,?_⟩
  · intro L h;obtain ⟨A,am,rfl⟩:=Finset.mem_image.mp h;exact (ker_dimension A (ind _ am)).le
  intro w hw;obtain ⟨A,am,van⟩:=co w hw
  exact ⟨_,Finset.mem_image.mpr ⟨A,am,rfl⟩,funext fun i=>(realRows_coord A w i).trans (van i)⟩
end EAC.ResultI.StrictCone.Star16
end
