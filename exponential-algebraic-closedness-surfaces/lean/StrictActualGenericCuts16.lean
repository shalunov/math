module
public import StrictSlicePersistence16
public import TropicalGeometricFibre15
public import TropicalUnion15
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.StrictCone.FlatSlice16
variable {n h:ℕ} {W:Set (Point n)}
theorem in_kernel_iff {r:ℕ} (A:Rows r n) (x:WeightCone n):
    x∈(realRows A).ker ↔ ∀i,wt (A i) x=0:=by
  constructor
  · intro h i;exact (realRows_coord A x i).symm.trans (congrFun h i)
  intro eq;exact funext fun i=>(realRows_coord A x i).trans (eq i)

theorem fixed_kernel {Z:Set (Point n)} (cz:ClosedG Z) (ne:Z.Nonempty) (H:Rows h n)
    (b:Vec h) (fix:∀p∈Z,monMap H p.2=b):Trop Z⊆(realRows H).ker:=by
  obtain ⟨p,hp⟩:=ne
  intro w hw;apply (in_kernel_iff H w).mpr;intro i
  by_cases z:H i=0
  · simp [z,wt]
  apply character_annihilates z (c:=b i)
  · rw [←fix p hp];exact mon_torus H (cz.1 p hp) i
  · intro a ha;exact congrFun (fix a ha) i
  exact hw

/-- A single actual irreducible complex generic H-fibre simultaneously
preserves ALL regular transverse ambient flats cut by ker H. At each point
of these cuts, the entire slab germ is exactly the intersection, not
merely one surviving tropical vector. The closure statement includes
faces/edges of the global cut cones. -/
theorem actual_generic_cuts (hc:ClosedG W) (hi:Irred W) (H:Rows h n)
    (hd:Dominant W (fun p=>monMap H p.2)):
    ∃Z:Set (Point n),∃b:Vec h,ClosedG Z ∧ Irred Z ∧ Z⊆W ∧ (∀p∈Z,monMap H p.2=b) ∧
      ∀A:Rows 2 n,Function.Surjective (fun x:(realRows A).ker=>realRows H x.val) →
        closure (RegularFlat W A ∩ ((realRows H).ker:Set (WeightCone n)))⊆Trop Z ∧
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
  refine ⟨closure_minimal ?_ (closed_trop _),localCut⟩
  rintro w ⟨wr,wk⟩
  apply (localCut w wr).self_of_nhds.mpr
  exact ⟨(in_kernel_iff A w).mpr (wr.2.self_of_nhds.mp wr.1),wk⟩
end EAC.ResultI.StrictCone.FlatSlice16
end
