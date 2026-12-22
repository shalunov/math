module
public import WeightedEtaleParameters15
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 3
open Set HahnSeries
namespace EAC.ResultI.Weighted15

theorem residue_independent {K A L:Type} [Field K] [CommRing A] [Algebra K A]
    [Field L] [Algebra K L] (θ:A→ₐ[K]L) {d:ℕ} (z:Fin d→A)
    (ind:AlgebraicIndependent K (θ∘z)) :
    let Q:=RingHom.ker θ.toRingHom
    letI:Q.IsPrime:=RingHom.ker_isPrime _
    AlgebraicIndependent K (fun i=>algebraMap A Q.ResidueField (z i)) := by
  let Q:=RingHom.ker θ.toRingHom
  letI:Q.IsPrime:=RingHom.ker_isPrime _
  let u:=Ideal.Quotient.mkₐ K Q
  let h:=Ideal.Quotient.liftₐ Q θ (fun _ a=>a)
  have i:AlgebraicIndependent K (u∘z):=AlgebraicIndependent.of_comp h ind
  let v:=IsScalarTower.toAlgHom K (A⧸Q) Q.ResidueField
  exact i.map' (f:=v) (show Function.Injective v from Q.injective_algebraMap_quotient_residueField)

def PhysicalEtaleOpen {A:Type} [CommRing A] [Algebra ℂ A] {d:ℕ}
    (Q:Ideal A) (z:Fin d→A) (t:A):Prop :=
  letI := (parameterMap z t).toRingHom.toAlgebra
  ∃f:A,f∉Q ∧ Algebra.Etale (ParameterRing d) (Localization.Away f)

theorem etale_of_center {A L:Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [Field L] [Algebra ℂ L] (θ:A→ₐ[ℂ]L)
    (Q:Ideal A) [Q.IsPrime] (eq:RingHom.ker θ.toRingHom=Q)
    [IsDiscreteValuationRing (Localization.AtPrime Q)] (t:A)
    (ord:Irreducible (algebraMap A (Localization.AtPrime Q) t)) (ht:t∈Q)
    {d:ℕ} (z:Fin d→A) (ind:AlgebraicIndependent ℂ (θ∘z))
    (bound:∀m (v:Fin m→A),AlgebraicIndependent ℂ v→m≤d+1) : PhysicalEtaleOpen Q z t := by
  subst Q
  exact etale_over_parameters _ t ord ht z (residue_independent θ z ind) bound
end EAC.ResultI.Weighted15
end
