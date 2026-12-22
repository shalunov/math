module
public import WeightedValuationContact16
public import ProjectivePhysicalRestriction15
@[expose] public section
noncomputable section
open Set Polynomial Algebra Cardinal
open scoped Classical
namespace EAC.ResultI.Pivot15.Gauss
open Weighted15 Return14
variable {D:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] {n:ℕ}
theorem dilation_lift (Y:Set (Vec n))(f:CoordRing Y→ₐ[ℂ]FractionRing D)(U:Rows n n)(w:Fin n→ℕ)
    (π:D)(s:Fin n→D)
    (rep:∀i,algebraMap D (FractionRing D) (s i)=(algebraMap D _ π)^w i*linearRows U (f∘variableAt Y) i):
    let v:=changeTime f π∘physicalCoordinates Y U w
    ∃h:ScaledChart ℂ v→ₐ[ℂ]D[X],Function.Injective h ∧ h (chartGen v none)=C π*X ∧
      ∀i,h (chartGen v (some i))=C (s i)*X^w i:=by
  let v:=changeTime f π∘physicalCoordinates Y U w
  let q:Option (Fin n)→D[X]:=fun o=>o.elim (C π*X) (fun i=>C (s i)*X^w i)
  have eq (o):includePoly (q o)=v o:=by
    cases o with
    | none=>exact (changeTime_X f π).symm
    | some i=>
      change includePoly (C _*X^_)=changeTime f π (X^_*C _)
      rw [lifted_fast π (w i) (s i) _ (rep i),map_mul,map_pow,changeTime_X,changeTime_C]
      congr 2
      change (∑j,(U i j:FractionRing D)*f (variableAt Y j))=f (∑j,algebraMap ℂ _ ((U i j):ℂ)*variableAt Y j)
      simp
  obtain ⟨h,hi,gen⟩:=lift_chart (includePoly (D:=D)) (includePoly_inj (D:=D)) q v eq
  exact ⟨h,hi,gen none,fun j=>gen (some j)⟩
variable [IsDiscreteValuationRing D]
def fibreAlg:(IsLocalRing.ResidueField D)[X]→ₐ[ℂ](cut D).ResidueField:=
  ⟨fibrePoly D,fun z=>tower_base (D:=D) z⟩
theorem fibreAlg_monomial (v:IsLocalRing.ResidueField D)(l:ℕ):
    fibreAlg (D:=D) (C v*X^l)=coeffMap D v*fibreVar D^l:=by
  change fibrePoly D (C _*X^_)=_
  rw [map_mul,map_pow,fibre_var];rfl
end EAC.ResultI.Pivot15.Gauss
end
