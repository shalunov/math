module
import all Mathlib.Algebra.MonoidAlgebra.Defs
public import StrictFamilySpecialize14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n d : ℕ}

def baseFibre (Y : Set (Vec (a+n))) (b : Vec a) : Set (Vec n) := {y | Fin.append b y∈Y}
abbrev FamilyRing (d : ℕ) (Y : Set (Vec (a+n))) := MvPolynomial (Slope d n) (CoordRing Y)
def familyCoord (Y : Set (Vec (a+n))) : Fin a ⊕ AllPlanes d n → FamilyRing (a:=a) (n:=n) d Y :=
  Sum.elim (fun i=> C (variableAt Y (i.castAdd n))) (Sum.elim X (fun l=>∑i,X (l,i)*C (variableAt Y (i.natAdd a))))

theorem family_ft (Y : Set (Vec (a+n))) : Algebra.FiniteType ℂ (FamilyRing (a:=a) (n:=n) d Y) := by
  letI : Algebra.FiniteType ℂ (CoordRing Y) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal Y)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  exact Algebra.FiniteType.trans (S:=CoordRing Y) (by infer_instance) (by infer_instance)

/-- The incidence projection of the total coordinate ring is EXACTLY the affine incidences of
the actual fiber, before taking any closure, for each (not just generic) complex base value. -/
theorem family_coord_image (Y : Set (Vec (a+n))) (prime : ClosedPrime Y) (b : Vec a) (v : AllPlanes d n→ℂ) :
    (∃ω:FamilyRing (a:=a) (n:=n) d Y→ₐ[ℂ]ℂ,(fun i=>ω (familyCoord Y i))=Sum.elim b v) ↔
    ∃y∈baseFibre Y b,∃W,v=allObserved W y := by
  constructor
  · rintro ⟨ω,eq⟩
    let c:=IsScalarTower.toAlgHom ℂ (CoordRing Y) (FamilyRing (a:=a) (n:=n) d Y)
    let τ:=ω.comp c
    let z (i : Fin (a+n)):=τ (variableAt Y i)
    let y (i : Fin n):=z (i.natAdd a)
    let W (i:Slope d n):=ω (X i)
    have hz : z∈Y := coord_place_actual Y prime τ
    have left (i : Fin a) : z (i.castAdd n)=b i := congrFun eq (.inl i)
    have same : Fin.append b y=z := by
      funext i; refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · simpa only [Fin.append_left] using (left j).symm
      · simp [y]
    refine ⟨y,(show Fin.append b y∈Y from same ▸ hz),W,?_⟩
    funext i
    have h:ω (familyCoord Y (.inr i))=v i := congrFun eq (.inr i)
    rw [←h]
    rcases i with i|l
    · rfl
    · simp only [familyCoord,Sum.elim_inr,map_sum,map_mul,allObserved]
      rfl
  · rintro ⟨y,hy,W,rfl⟩
    let η := atPoint Y (Fin.append b y) hy
    let ω : FamilyRing (a:=a) (n:=n) d Y →ₐ[ℂ]ℂ := (aeval W).comp (MvPolynomial.mapAlgHom η)
    refine ⟨ω,?_⟩
    funext i
    rcases i with i|⟨l,j⟩|l <;>
      simp [ω,η,familyCoord,MvPolynomial.mapAlgHom_apply,allObserved]
    · exact (atPoint_var Y _ hy _).trans (Fin.append_left _ _ _)
    · apply Finset.sum_congr rfl
      intro i hi
      rw [show atPoint Y (Fin.append b y) hy (variableAt Y (i.natAdd a))=y i from (atPoint_var Y _ hy _).trans (Fin.append_right _ _ _)]
end EAC.ResultI.Return14
end
