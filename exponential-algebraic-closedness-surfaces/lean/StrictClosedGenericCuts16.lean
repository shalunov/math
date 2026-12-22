module
public import StrictBoundaryCuts16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.StrictCone.FlatSlice16
variable {n h:ℕ} {W:Set (Point n)}
/-- A single actual irreducible complex generic H-fibre simultaneously
preserves ALL regular transverse ambient flats cut by ker H. At each point
of these cuts, the entire slab germ is exactly the intersection, not
merely one surviving tropical vector. The closure statement includes
faces/edges of the global cut cones. -/
theorem actual_boundary_cuts (hc:ClosedG W) (hi:Irred W) (H:Rows h n)
    (hd:Dominant W (fun p=>monMap H p.2)):
    ∃Z:Set (Point n),∃b:Vec h,ClosedG Z ∧ Irred Z ∧ Z⊆W ∧ (∀p∈Z,monMap H p.2=b) ∧
      ∀A:Rows 2 n,Function.Surjective (fun x:(realRows A).ker=>realRows H x.val) →
        closure (RegularFlat W A) ∩ ((realRows H).ker:Set (WeightCone n))⊆Trop Z ∧
        ∀x∈RegularFlat W A, ∀ᶠ y in 𝓝 x,
          y∈Trop Z ↔ y∈(realRows A).ker ⊓ (realRows H).ker:=by
  apply with_generic hi
  intro K _ _ _ q hq
  obtain ⟨Z,b,cz,iz,sw,fix,eq⟩:=generic_character_fibre hc hq H hd
  let t:=genericCharacter hc hq
  let U:=IntermediateField.adjoin ℂ (range (fun i=>t.val (H i)))
  have ambient:Trop W=TropAt ℂ t:=trop_eq_generic hc hq
  have ker:=fixed_kernel cz iz.1 H b fix
  refine ⟨Z,b,cz,iz,sw,fix,fun A onto=>?_⟩
  have localCut (x:WeightCone n) (rx:x∈RegularFlat W A):
      ∀ᶠ y in 𝓝 x,y∈Trop Z ↔ y∈(realRows A).ker ⊓ (realRows H).ker:=by
    have germ:∀ᶠ y in 𝓝 x,y∈Trop W ↔ y∈(realRows A).ker:=rx.2.mono fun y h=>h.trans (in_kernel_iff _ _).symm
    filter_upwards [germ,germ.eventually_nhds] with y agree full
    constructor
    · intro hz;exact ⟨agree.mp (trop_mono sw hz),ker hz⟩
    intro h;rw [eq]
    exact persistence t H y (realRows A).ker h.1 h.2 onto
      (full.mono fun v f hv=>ambient ▸ f.mpr hv)
  refine ⟨?_,localCut⟩
  rintro w ⟨wr,wk⟩
  rw [eq];apply boundary_persistence t H w wk
  rw [←ambient];exact flat_in_generic_closure H A onto wr
end EAC.ResultI.StrictCone.FlatSlice16
end
