module
public import ProjectiveEndsCofinal16
public import WeightedAffineAtlas15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Pivot15.Ends
open Normal14 StrictCone Return14 Weighted15
variable {n:ℕ}
def OneEnd (S:Set (Vec n)):Prop:=∀(A B:Set (Vec n)),IsOpen A→IsOpen B→Disjoint A B→
    ∀r:ℝ,(∀x∈S,r<‖x‖→x∈A∪B)→∃T:ℝ,(∀x∈S,T<‖x‖→x∈A) ∨ (∀x∈S,T<‖x‖→x∈B)
/-- Every complex irreducible closed affine surface has a single
topological end, in the ambient Euclidean topology including singularities. -/
theorem affine_one_end (S:Set (Vec n))(pr:ClosedPrime S)(lo:AtLeast S id 2)(hi:¬AtLeast S id 3):OneEnd S:=by
  letI:(coordIdeal S).IsPrime:=coordPrime S pr
  let T:=CoordRing S
  obtain ⟨d,b,bi,int⟩:=exists_integral_inj_algHom_of_fg ℂ (CoordRing S)
  letI:Algebra (BP d) T:=b.toRingHom.toAlgebra
  letI:IsScalarTower ℂ (BP d) T:=IsScalarTower.of_algebraMap_eq fun c=>(b.commutes c).symm
  letI:FaithfulSMul (BP d) T:=(faithfulSMul_iff_algebraMap_injective ..).mpr bi
  letI:Algebra.IsIntegral (BP d) T:=⟨int⟩
  have eq:d=2:=by
    obtain ⟨v,vb⟩:=exists_isTranscendenceBasis ℂ (BP d)
    have h:=vb.cardinalMk_eq_trdeg.symm.trans (vb.algebraMap_comp (A:=T)).cardinalMk_eq_trdeg
    have num:(d:Cardinal.{0})=2:=by simpa [T,BP,affine_chart_dimension pr lo hi] using h
    exact_mod_cast num
  subst d
  letI:Algebra.FiniteType (BP 2) T:=.of_restrictScalars_finiteType ℂ _ _
  letI:Module.Finite (BP 2) T:=Algebra.IsIntegral.finite
  choose P Peq using fun i:Fin 2=>Ideal.Quotient.mk_surjective (b (X i))
  let π:=fun x:Vec n=>fun i=>eval x (P i)
  have cp:Continuous π:=continuous_pi fun i=>continuous_iff_continuousAt.mpr fun x=>(polynomial_analytic (P i) x).continuousAt
  have base (τ:T→ₐ[ℂ]ℂ):baseValue (d:=2) τ=π (τ∘variableAt S):=funext (fun i=>(congrArg τ (Peq i).symm).trans (affine_place_eval τ _))
  intro A B oa ob dis r cover
  obtain ⟨R,side⟩:=coordinate_end (variableAt S) π cp base A B oa ob dis r (fun τ=>cover _ (affine_place_actual pr τ))
  have endAt {Y:Set (Vec n)} (all:∀τ:T→ₐ[ℂ]ℂ,R<‖τ∘variableAt S‖→τ∘variableAt S∈Y):
      ∀x∈S,R<‖x‖→x∈Y:=by
    intro x hx big;have id:atPoint S x hx∘variableAt S=x:=funext (atPoint_var S x hx)
    rw [←id] at big ⊢;exact all _ big
  exact ⟨R,side.imp endAt endAt⟩
end EAC.ResultI.Pivot15.Ends
end
