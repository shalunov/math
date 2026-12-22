module
public import StrictIncidenceRing14
public import StrictProjectionClosed14
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Return14
variable {ι κ T : Type} [Fintype ι] [Fintype κ] [CommRing T] [IsDomain T] [Algebra ℂ T]

theorem eliminant_of_gap (φ : MvPolynomial ι ℂ→ₐ[ℂ]T) (k : κ→ι)
    (keep : AlgebraicIndependent ℂ (fun i=>φ (X (k i)))) (upper : trdeg ℂ T≤Fintype.card κ)
    (gap : Fintype.card ι=Fintype.card κ+1) :
    ∃F : MvPolynomial ι ℂ,Prime F ∧ ∀P,φ P=0 ↔ F∣P := by
  let e := (Fintype.equivFin κ).symm
  let P (i : Fin (Fintype.card κ)) := (X (k (e i)) : MvPolynomial ι ℂ)
  have ind : AlgebraicIndependent ℂ (φ ∘ P) := keep.comp e e.injective
  have deg : trdeg ℂ (MvPolynomial ι ℂ)=(Fintype.card κ:Cardinal)+1 := by
    rw [MvPolynomial.trdeg_of_isDomain,lift_id,mk_fintype,gap,Nat.cast_add,Nat.cast_one]
  have notinj : ¬Function.Injective φ := by
    intro inj
    have h := (trdeg_le_of_injective φ inj).trans upper
    rw [deg] at h
    have : Fintype.card κ+1 ≤ Fintype.card κ := by exact_mod_cast h
    omega
  exact single_equation φ P ind deg.le notinj

theorem incidence_upper {n d : ℕ} (Y : Set (Vec n)) (pr : ClosedPrime Y) (upper : ¬AtLeast Y id (d+1)) :
    trdeg ℂ (IncRing d Y) ≤ (Fintype.card (Kept d n) : Cardinal) := by
  letI : (coordIdeal Y).IsPrime := coordPrime Y pr
  rw [←trdeg_add_eq ℂ (CoordRing Y) (A:=IncRing d Y),MvPolynomial.trdeg_of_isDomain,lift_id]
  have h := add_le_add_left (coordinate_degree Y pr upper) (#(Slope d n))
  simpa [Kept,Fintype.card_sum,mk_fintype,add_comm] using h

theorem principal_incidence {n d : ℕ} (Y : Set (Vec n)) (pr : ClosedPrime Y) (low : AtLeast Y id d)
    (upper : ¬AtLeast Y id (d+1)) :
    ∃F : MvPolynomial (AllPlanes d n) ℂ,Prime F ∧ ∀P,incEval Y P=0 ↔ F∣P := by
  letI : (coordIdeal Y).IsPrime := coordPrime Y pr
  have eq (i : Kept d n) : incEval Y (X (keepPos i))=incAt Y (keepPos i) := aeval_X _ _
  refine eliminant_of_gap (incEval Y) keepPos ?_ (incidence_upper Y pr upper) ?_
  · simp only [eq]; exact keep_independent Y low
  · simp [Kept,AllPlanes]; omega
end EAC.ResultI.Return14
end
