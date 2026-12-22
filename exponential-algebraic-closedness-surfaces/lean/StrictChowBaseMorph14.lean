module
public import StrictChowIdentify14
public import StrictFamilyChowBank14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n : ℕ}
def ProjectsTo (B:Set (Vec a)) (Y:Set (Vec (a+n))) := ∀z∈Y,(fun j=>z (j.castAdd n))∈B

def coordinatePull (B:Set (Vec a)) (Y:Set (Vec (a+n))) (dom:ProjectsTo B Y) :
    CoordRing B→ₐ[ℂ]CoordRing Y :=
  Ideal.Quotient.liftₐ (coordIdeal B) (aeval (fun j=>variableAt Y (j.castAdd n))) (fun P hp=>by
    apply points_separate
    intro z hz
    rw [MvPolynomial.comp_aeval_apply]
    change aeval (R:=ℂ) (fun j=>atPoint Y z hz (variableAt Y (j.castAdd n))) P=0
    simp only [atPoint_var,aeval_eq_eval]
    exact hp _ (dom z hz))

def incidencePull (d:ℕ) (B:Set (Vec a)) (Y:Set (Vec (a+n))) (dom:ProjectsTo B Y) :
    CoordRing B→ₐ[ℂ]FamilyRing (a:=a) (n:=n) d Y :=
  (IsScalarTower.toAlgHom ℂ (CoordRing Y) _).comp (coordinatePull B Y dom)

def baseSlot (B:Set (Vec a)) (τ:CoordRing B→ₐ[ℂ]ℂ) : Vec a := fun i=>τ (variableAt B i)
def planeSlot (d:ℕ) (Y:Set (Vec (a+n))) : AllPlanes d n→FamilyRing (a:=a) (n:=n) d Y :=
  fun j=>familyCoord Y (.inr j)
theorem pull_var (d:ℕ) (B:Set (Vec a)) (Y:Set (Vec (a+n))) (dom:ProjectsTo B Y) (i:Fin a) :
    incidencePull d B Y dom (variableAt B i)=familyCoord (d:=d) Y (.inl i) := by
  change C (aeval (R:=ℂ) (fun j=>variableAt Y (j.castAdd n)) (X i))=C (variableAt Y (i.castAdd n))
  rw [aeval_X]
theorem baseSlot_injective (B:Set (Vec a)) : Function.Injective (baseSlot B) := by
  intro τ η eq
  apply AlgHom.ext_of_adjoin_eq_top (variableAt_spans B)
  rintro _ ⟨i,rfl⟩
  exact congrFun eq i

theorem relative_places (d:ℕ) (B:Set (Vec a)) (Y:Set (Vec (a+n))) (dom:ProjectsTo B Y)
    (pr:ClosedPrime Y) (τ:CoordRing B→ₐ[ℂ]ℂ) (v:AllPlanes d n→ℂ) :
    (∃ω:FamilyRing (a:=a) (n:=n) d Y→ₐ[ℂ]ℂ,ω.comp (incidencePull d B Y dom)=τ ∧ (fun j=>ω (planeSlot d Y j))=v) ↔
      v∈fibreInc Y (baseSlot B τ) := by
  rw [←show (∃ω:FamilyRing (a:=a) (n:=n) d Y→ₐ[ℂ]ℂ,(fun i=>ω (familyCoord Y i))=Sum.elim (baseSlot B τ) v) ↔ v∈fibreInc Y (baseSlot B τ) from family_coord_image Y pr _ v]
  constructor
  · rintro ⟨ω,over,rfl⟩
    refine ⟨ω,funext (fun j=>?_ )⟩
    rcases j with i|j
    · change ω (familyCoord Y (.inl i))=τ (variableAt B i)
      rw [←pull_var d B Y dom i]
      exact DFunLike.congr_fun over _
    · rfl
  · rintro ⟨ω,eq⟩
    refine ⟨ω,baseSlot_injective B (funext (fun i=>?_)),funext (fun j=>congrFun eq (.inr j))⟩
    change ω (incidencePull d B Y dom (variableAt B i))=τ (variableAt B i)
    rw [pull_var]
    exact congrFun eq (.inl i)

theorem ann_fiber {D:ℕ} (d:ℕ) (B:Set (Vec a)) (Y:Set (Vec (a+n))) (dom:ProjectsTo B Y)
    (pr:ClosedPrime Y) (τ:CoordRing B→ₐ[ℂ]ℂ) (c:BoxSlot (AllPlanes d n) D→ℂ) :
    annAt (incidencePull d B Y dom) (observedMonomial (planeSlot d Y)) τ c ↔
       incEval (baseFibre Y (baseSlot B τ)) (pack c)=0 := by
  rw [←fibre_ideal (a:=a) (n:=n) (d:=d) Y (baseSlot B τ) (pack c)]
  constructor
  · intro ann v mem
    obtain ⟨ω,over,rfl⟩:=(relative_places d B Y dom pr τ v).mpr mem
    rw [observed_eval c (planeSlot d Y) ω]
    exact ann ω over
  · intro van ω over
    rw [←observed_eval c (planeSlot d Y) ω]
    exact van _ ((relative_places d B Y dom pr τ _).mp ⟨ω,over,rfl⟩)
end EAC.ResultI.Return14
end
