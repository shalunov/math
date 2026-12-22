module
public import StrictConstructibleCalculus14
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial PrimeSpectrum Topology
open scoped Classical
namespace EAC.ResultI.Return14
variable {R S J : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] [Fintype J]

def annAt (g : R→ₐ[ℂ]S) (x:J→S) (τ:R→ₐ[ℂ]ℂ) (c:J→ℂ) : Prop :=
  ∀ω:S→ₐ[ℂ]ℂ, ω.comp g=τ → ∑j,c j * ω (x j)=0

theorem map_base (g : R→ₐ[ℂ]S) (ω : MvPolynomial J S→ₐ[ℂ]ℂ) :
    restrictPlace (ω.comp (mapAlgHom g))=(restrictPlace ω).comp g := by
  ext r; simp [restrictPlace,coeffInc,MvPolynomial.mapAlgHom_apply,MvPolynomial.algebraMap_eq]

theorem map_slot (g : R→ₐ[ℂ]S) (ω : MvPolynomial J S→ₐ[ℂ]ℂ) :
    slot (ω.comp (mapAlgHom g))=slot ω := by
  funext j; simp [slot,MvPolynomial.mapAlgHom_apply]

/-- The exact relative kernel of a finite list of functions on an arbitrary affine morphism
is constructible in its base and coefficient vector, even where fiber dimension jumps. -/
theorem ann_constructible [IsNoetherianRing R] [Algebra.FiniteType ℂ S] (g:R→ₐ[ℂ]S) (x:J→S) :
    PlaceConstructible (MvPolynomial J R) (fun ρ=>annAt g x (restrictPlace ρ) (slot ρ)) := by
  let A := (∑j,X j * C (x j) : MvPolynomial J S)
  have ev (ω : MvPolynomial J S→ₐ[ℂ]ℂ) : ω A=∑j,slot ω j*(restrictPlace ω) (x j) := by
    simp [A,slot,restrictPlace,coeffInc,MvPolynomial.algebraMap_eq]
  have neg := (neq_zero_test A).image (mapAlgHom g)
  apply (PlaceConstructible.not neg).congr
  intro ρ
  constructor
  · intro none ω over
    by_contra nz
    let α:=tuplePlace ω (slot ρ)
    have ne : α A≠0 := by simpa only [ev,α,tuple_restrict,tuple_slot] using nz
    apply none ⟨α,ne,?_⟩
    rw [←recover_tuple (α.comp (mapAlgHom g)),map_base,map_slot]
    simp only [α,tuple_restrict,tuple_slot,over,recover_tuple]
  · rintro van ⟨ω,live,over⟩
    have eq:= (map_base g ω).symm.trans (congrArg restrictPlace over)
    have sl:= (map_slot g ω).symm.trans (congrArg slot over)
    exact live ((ev ω).trans (sl ▸ van (restrictPlace ω) eq))
end EAC.ResultI.Return14
end
