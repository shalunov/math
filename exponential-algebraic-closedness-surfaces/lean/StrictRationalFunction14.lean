module
public import StrictGenericRational14
public import StrictRationalSpread14
@[expose] public section
noncomputable section
open Set Algebra Polynomial PrimeSpectrum Topology
open scoped Classical
namespace EAC.ResultI.Return14
variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]

def scalarPlace (τ : R→ₐ[ℂ]ℂ) (w : ℂ) : R[X]→ₐ[ℂ]ℂ := eval₂AlgHom τ w (fun _=>Commute.all ..)

theorem scalarPlace_base (τ : R→ₐ[ℂ]ℂ) (w:ℂ) : (scalarPlace τ w).comp CAlgHom=τ := by
  ext r
  exact eval₂_C ..

theorem scalarPlace_var (τ : R→ₐ[ℂ]ℂ) (w:ℂ) : (scalarPlace τ w) X=w := eval₂_X ..

theorem scalarPlace_test (D : BasicConstructibleSetData R[X]) (τ : R→ₐ[ℂ]ℂ) (w:ℂ) :
    placePoint (scalarPlace τ w)∈D.toSet ↔ rowHolds D τ.toRingHom w := basic_places D _

/-- A single-valued constructible scalar graph over a dense subset of an irreducible affine base
is the graph of one rational function on a nonempty principal open. This statement concerns all
complex points of that open. Neither smoothness nor rationality of the total space is assumed. -/
theorem rational_function_on_open (P : (R→ₐ[ℂ]ℂ)→ℂ→Prop)
    (graph : PlaceConstructible R[X] (fun ω=>P (ω.comp CAlgHom) (ω X)))
    (func : ∀τ z w,P τ z→P τ w→z=w)
    (dense : ∀r : R,r≠0 → ∃τ:R→ₐ[ℂ]ℂ,τ r≠0 ∧ ∃z,P τ z) :
    ∃a b h:R,h≠0 ∧ ∀τ:R→ₐ[ℂ]ℂ,τ h≠0 → τ b≠0 ∧ P τ (τ a/τ b) := by
  obtain ⟨Z,hZ,eq⟩:=graph
  obtain ⟨S,rfl⟩:=exists_constructibleSetData_iff.mpr hZ
  have place (τ:R→ₐ[ℂ]ℂ) (z:ℂ) : P τ z ↔ placePoint (scalarPlace τ z)∈S.toSet := by
    simpa only [scalarPlace_base,scalarPlace_var] using eq (scalarPlace τ z)
  have generic : zeroPrime R∈comap Polynomial.C '' S.toSet := by
    apply generic_of_dense (isConstructible_comap_C S.isConstructible_toSet)
    intro r ne
    obtain ⟨τ,nτ,z,hz⟩:=dense r ne
    refine ⟨τ,nτ,placePoint (scalarPlace τ z),(place τ z).mp hz,?_⟩
    apply PrimeSpectrum.ext
    ext x
    change (scalarPlace τ z) (Polynomial.C x)=0 ↔ τ x=0
    exact Iff.of_eq (congrArg (·=0) (show scalarPlace τ z (Polynomial.C x)=τ x from eval₂_C ..))
  obtain ⟨p,mem,dom⟩:=generic
  change p∈⋃c∈S,c.toSet at mem
  simp only [mem_iUnion,exists_prop] at mem
  obtain ⟨D,hD,hit⟩:=mem
  have sub (τ:R→ₐ[ℂ]ℂ) (z:ℂ) (hz:rowHolds D τ.toRingHom z) : P τ z :=
    (place τ z).mpr (Set.mem_iUnion.mpr ⟨D,Set.mem_iUnion.mpr ⟨hD,(scalarPlace_test D τ z).mpr hz⟩⟩)
  obtain ⟨t,rt⟩:=prime_chart_rational D (fun τ z w l r=>func τ z w (sub _ _ l) (sub _ _ r)) p hit dom
  obtain ⟨a,b,h,nh,open_⟩:=spread_row_fraction D t rt
  exact ⟨a,b,h,nh,fun τ live=>⟨(open_ τ live).1,sub _ _ (open_ τ live).2⟩⟩
end EAC.ResultI.Return14
end
