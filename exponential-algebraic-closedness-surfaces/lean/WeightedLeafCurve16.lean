module
public import WeightedLeafDimension16
@[expose] public section
noncomputable section
open Set Algebra Polynomial Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Phase15 Return14 Normal14 StrictCone StrictCone.Freeze15 StrictCone.Freeze15.Rows
variable {n:ℕ} {V:Set (Point n)}
theorem time_degree (A:Type)[CommRing A][IsDomain A][Algebra ℂ A]:trdeg ℂ (TF A)=trdeg ℂ A+1:=by
  have frac (B:Type)[CommRing B][IsDomain B][Algebra ℂ B]:
      trdeg ℂ (FractionRing B)=trdeg ℂ B:=by
    have z:trdeg B (FractionRing B)=0:=trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic (S:=FractionRing B) (nonZeroDivisors B))
    exact (show trdeg ℂ B=trdeg ℂ (FractionRing B) by simpa only [z,add_zero] using (trdeg_add_eq ℂ B (A:=FractionRing B))).symm
  change trdeg ℂ (FractionRing (Polynomial (CF A)))=_
  rw [frac,←trdeg_add_eq ℂ (CF A) (A:=Polynomial (CF A)),Polynomial.trdeg_of_isDomain]
  rw [show trdeg ℂ (CF A)=trdeg ℂ A from frac A]

theorem first_curve (sf:Surface V)(w:WeightedContact V)(base:w.onBase):
    let S:=addClosure V
    letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
    let A:=CoordRing S
    let v:=physicalMap A ∘ paramPoly w S
    let T:=IntermediateField.adjoin ℂ {v 0}
    ∃c:ℂ, let z:=v 1+algebraMap ℂ (TF A) c*v 2
      let F:=algebraicClosure (IntermediateField.adjoin T {z}) (TF A)
      trdeg F (TF A)=1 ∧ ∀r:Row n,r≠0→Transcendental F
          (algebraMap (CF A) (TF A) (rowVal S r)):=by
  let S:=addClosure V
  let pr:ClosedPrime S:=Pivot15.additive_prime sf.1.2.1
  letI:(coordIdeal S).IsPrime:=coordPrime S pr
  let A:=CoordRing S
  let v:=physicalMap A ∘ paramPoly w S
  have ind:AlgebraicIndependent ℂ v:=(physical_parameters_free sf w base).map' (f:=physicalMap A) (physicalMap_inj A)
  have deg:trdeg ℂ A≤2:=by simpa using coordinate_degree S pr (Pivot15.additive_upper sf.2.2.2)
  have cap:trdeg ℂ (TF A)≤3:=by
    rw [time_degree];exact (add_le_add_left deg 1).trans (by norm_num)
  obtain ⟨c,fr⟩:=first_slice sf w base
  exact ⟨c,residual_one v ind cap c,fr⟩
end EAC.ResultI.Weighted15.Leaf16
end
