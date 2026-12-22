module
public import ProjectiveZariski15
@[expose] public section
noncomputable section
open Set Topology TopologicalSpace
namespace EAC.ResultI.Pivot15
open StrictInitial
variable {n:ℕ} {V:Set (Point n)} {D:Set (Vec n)}

theorem subspace_irred {Y:Type} [TopologicalSpace Y] {A B:Set Y} (ab:A⊆B) (h:IsIrreducible A):
    IsIrreducible ((Subtype.val ⁻¹' A):Set B) := by
  let g:A→B:=Set.inclusion ab
  haveI : IrreducibleSpace A:=isIrreducible_iff_irreducibleSpace.mp h
  have im:=(IrreducibleSpace.isIrreducible_univ A).image g (continuous_inclusion ab).continuousOn
  have eq:g '' univ=Subtype.val ⁻¹' A:=by
    ext x;constructor
    · rintro ⟨y,_,rfl⟩;exact y.2
    intro y;exact ⟨⟨x.1,y⟩,trivial,Subtype.ext rfl⟩
  rwa [eq] at im

def boundarySpace (V:Set (Point n)) (a:Fin n):Set (ZVec n):=locus (boundaryChart V a)
def chartPiece (V:Set (Point n)) (a:Fin n) (D:Set (Vec n)) : Set (boundarySpace V a):=
  Subtype.val ⁻¹' locus (StrictInitial.chart D a)

theorem piece_is_component (h:InitialComponent V D) (a:Fin n) (some:∃x∈D,x a≠0):
    chartPiece V a D∈irreducibleComponents (boundarySpace V a) := by
  obtain ⟨sub,pr,mx,_⟩:=component h a some
  obtain ⟨dcl,dir⟩:=(topological_prime _).mp pr
  rw [irreducibleComponents_eq_maximals_closed]
  refine ⟨⟨dcl.preimage continuous_subtype_val,subspace_irred sub dir⟩,?_⟩
  rintro Y ⟨yc,yi⟩ DY
  let Y':Set (ZVec n):=Subtype.val '' Y
  have prim:ClosedPrime Y':= (topological_prime _).mpr ⟨(boundary_closed V a).isClosedEmbedding_subtypeVal.isClosedMap _ yc,
    yi.image Subtype.val continuous_subtype_val.continuousOn⟩
  have eq:=mx Y' (fun z dz=>⟨⟨z,sub dz⟩,DY dz,rfl⟩) (by rintro _ ⟨y,hy,rfl⟩;exact y.prop) prim
  intro y yy;change y.val∈StrictInitial.chart D a;rw [←eq];exact ⟨y,yy,rfl⟩

/-- Over the literal projected section, a proper dominant modification supplies
an actual irreducible component that maps onto the selected chart of D. -/
theorem proper_component_above {X:Type} [TopologicalSpace X] [NoetherianSpace X]
    (h:InitialComponent V D) (a:Fin n) (some:∃x∈D,x a≠0) {f:X→boundarySpace V a}
    (hf:Continuous f) (closed:IsClosedMap f) (dominant:DenseRange f) :
    ∃C∈irreducibleComponents X, f '' C=chartPiece V a D := by
  apply covers_component hf closed _ (piece_is_component h a some)
  have cl:IsClosed (range f):=by simpa using closed univ isClosed_univ
  exact range_eq_univ.mp (cl.closure_eq ▸ dominant.closure_eq)
end EAC.ResultI.Pivot15
end
