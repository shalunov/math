module
public import StrictConstructibleImages14
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial PrimeSpectrum Topology
open scoped Classical
namespace EAC.ResultI.Return14
variable {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]

theorem PlaceConstructible.congr {P Q : (R→ₐ[ℂ]ℂ)→Prop} (h : PlaceConstructible R P)
    (eq : ∀τ,P τ ↔ Q τ) : PlaceConstructible R Q := by
  obtain ⟨S,c,e⟩:=h; exact ⟨S,c,fun τ=>(eq τ).symm.trans (e τ)⟩

theorem PlaceConstructible.pull {P : (R→ₐ[ℂ]ℂ)→Prop} (h : PlaceConstructible R P) (f:R→ₐ[ℂ]T) :
    PlaceConstructible T (fun ω=>P (ω.comp f)) := by
  obtain ⟨S,c,e⟩:=h
  obtain ⟨D,rfl⟩:=exists_constructibleSetData_iff.mpr c
  exact ⟨(D.map f.toRingHom).toSet,ConstructibleSetData.isConstructible_toSet _,fun τ=>by
    rw [ConstructibleSetData.toSet_map,Set.mem_preimage]; exact e (τ.comp f)⟩

theorem neq_zero_test (a:R) : PlaceConstructible R (fun τ=>τ a≠0) :=
  ⟨basicOpen a,isConstructible_basicOpen,fun _=>Iff.rfl⟩

theorem equal_test (a b:R) : PlaceConstructible R (fun τ=>τ a=τ b) :=
  (neq_zero_test (a-b)).not.congr (fun _=>by simp [map_sub,sub_eq_zero])

theorem all_test {J:Type} [Fintype J] (P : J→(R→ₐ[ℂ]ℂ)→Prop) (h : ∀j,PlaceConstructible R (P j)) :
    PlaceConstructible R (fun τ=>∀j,P j τ) := by
  choose S hs es using h
  refine ⟨⋂j,S j,?_,fun τ=>?_⟩
  · exact IsConstructible.iInter hs
  · simp [es]

def coeffInc (R : Type) [CommRing R] [Algebra ℂ R] (J : Type) : R→ₐ[ℂ]MvPolynomial J R :=
  IsScalarTower.toAlgHom ℂ R (MvPolynomial J R)
def restrictPlace {J : Type} (ω : MvPolynomial J R→ₐ[ℂ]ℂ) := ω.comp (coeffInc R J)
def slot {J : Type} (ω : MvPolynomial J R→ₐ[ℂ]ℂ) (j:J) := ω (X j)
def tuplePlace {J : Type} (τ : R→ₐ[ℂ]ℂ) (z : J→ℂ) : MvPolynomial J R→ₐ[ℂ]ℂ :=
  (aeval z).comp (mapAlgHom τ)

theorem tuple_restrict {J : Type} (τ : R→ₐ[ℂ]ℂ) (z : J→ℂ) : restrictPlace (tuplePlace τ z)=τ := by
  ext r; simp [restrictPlace,tuplePlace,coeffInc,MvPolynomial.mapAlgHom_apply,MvPolynomial.algebraMap_eq]

theorem tuple_slot {J : Type} (τ : R→ₐ[ℂ]ℂ) (z : J→ℂ) : slot (tuplePlace τ z)=z := by
  funext i; simp [slot,tuplePlace,MvPolynomial.mapAlgHom_apply]

theorem recover_tuple {J : Type} (ω : MvPolynomial J R→ₐ[ℂ]ℂ) : tuplePlace (restrictPlace ω) (slot ω)=ω := by
  apply AlgHom.coe_ringHom_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    change tuplePlace _ _ (C r)=ω (C r)
    simp [tuplePlace,MvPolynomial.mapAlgHom_apply,restrictPlace,coeffInc,MvPolynomial.algebraMap_eq]
  · intro j; exact congrFun (tuple_slot _ _) j
end EAC.ResultI.Return14
end
