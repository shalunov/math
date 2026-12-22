module
import all Mathlib.Algebra.MonoidAlgebra.Defs
public import StrictIncidenceWitness14
public import StrictIncidenceEliminant14
public import StrictCoordinateProjection14
@[expose] public section
noncomputable section
open Set Topology MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {d n : ℕ}

set_option backward.isDefEq.respectTransparency false

private theorem inc_ft (Y : Set (Vec n)) (d : ℕ) : Algebra.FiniteType ℂ (IncRing d Y) := by
  letI : Algebra.FiniteType ℂ (CoordRing Y) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal Y)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  exact Algebra.FiniteType.trans (S:=CoordRing Y) (by infer_instance) (by infer_instance)

private theorem kept_ind (Y : Set (Vec n)) (low : AtLeast Y id d) :
    AlgebraicIndependent ℂ (fun i : Kept d n=>incEval Y (X (keepPos i))) := by
  have eq (i : Kept d n) : incEval Y (X (keepPos i))=incAt Y (keepPos i) := aeval_X _ _
  simp only [eq]
  exact keep_independent Y low

def incTest {n d : ℕ} : Set ((AllPlanes d n→ℂ)×Vec (n+1)) := {z | Through (planeRows z.1) z.2}

private theorem generic_proj (Y : Set (Vec n)) (pr : ClosedPrime Y) (ω : IncRing d Y→ₐ[ℂ]ℂ) : ∃p∈projectiveLocus Y,((fun i=>ω (incEval Y (X i))),p)∈incTest := generic_incidence_witness Y pr ω

set_option maxHeartbeats 100000 in
private theorem all_hits (Y : Set (Vec n)) (pr : ClosedPrime Y) (low : AtLeast Y id d)
    (upper : ¬AtLeast Y id (d+1)) (F : MvPolynomial (AllPlanes d n) ℂ)
    (gen : ∀P,incEval Y P=0 ↔ F∣P) :
    ∀v, eval v F=0 → ∃p∈projectiveLocus Y,Through (planeRows v) p := by
  letI : (coordIdeal Y).IsPrime := coordPrime Y pr
  letI : Algebra.FiniteType ℂ (IncRing d Y):=inc_ft Y d
  let κ:=Kept d n
  change ∀v, eval v F=0 → ∃p∈projectiveLocus Y,(v,p)∈incTest
  refine compact_coordinate_projection (ι:=AllPlanes d n) (T:=IncRing d Y) (κ:=Kept d n) (E:=Vec (n+1))
    (incAt (d:=d) Y) (keepPos (d:=d) (n:=n)) (keep_independent (d:=d) Y low) (incidence_upper (d:=d) (n:=n) Y pr upper)
    F gen (projectiveLocus Y) (projective_compact Y) incTest (rows_incidence_closed (n:=n) (d:=d)) ?_
  intro ω
  have a:=generic_proj (n:=n) (d:=d) Y pr ω
  simp only [incEval,aeval_X] at a
  exact a

/-- Actual Chow incidence polynomial of an irreducible affine d-fold:
its zeros are exactly the hyperplane tuples meeting its normalized projective closure,
including intersections solely at infinity. No implicit given incidence form. -/
theorem actual_incidence_polynomial (Y : Set (Vec n)) (pr : ClosedPrime Y) (low : AtLeast Y id d)
    (upper : ¬AtLeast Y id (d+1)) :
    ∃F : MvPolynomial (AllPlanes d n) ℂ,Prime F ∧ ∀H : HBlocks (d+1) (n+1),
      eval (toCoeff H) F=0 ↔ ∃p∈projectiveLocus Y,Through H p := by
  obtain ⟨F,prime,gen⟩:=principal_incidence Y pr low upper
  have all := all_hits Y pr low upper F gen
  refine ⟨F,prime,fun H=>⟨fun zero=>?_,?_⟩⟩
  · obtain ⟨p,mem,hit⟩:=all (toCoeff H) zero
    exact ⟨p,mem,by simpa only [mem_setOf_eq,rows_coeff] using hit⟩
  · rintro ⟨p,mem,hit⟩
    exact projective_incidence_vanishing Y F ((gen F).mpr dvd_rfl) p mem H hit
end EAC.ResultI.Return14
end
