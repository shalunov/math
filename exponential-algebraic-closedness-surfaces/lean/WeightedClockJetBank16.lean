module
public import WeightedClockJetMinor16
public import WeightedLeafOriginalClock16
public import WeightedLeafClockLaurent16
public import WeightedLeafDifferential16
public import WeightedLeafOriginalField16
public import WeightedLeafResidual16
@[expose] public section
noncomputable section
open Set Polynomial Algebra AddMonoidAlgebra
namespace EAC.ResultI.Weighted15.Leaf16.Clock
open Count.HP.Path.Relative.Slab StrictCone Wronskian16
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b:ℕ}
def WithJet (B:DifferentialLeaf R)(z:Fin b→R):Prop:=
  letI:=timeAlgebra (Algebra.ofId ℂ B.L)
  letI:=timeAlgebra (Algebra.ofId ℂ Mero.M)
  letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  letI:IsScalarTower (T ℂ) (T B.L) (T Mero.M):=time_tower (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  ∃(δ:Derivation (T ℂ) (T B.L) (T B.L))(D:Derivation (T ℂ) (T Mero.M) (T Mero.M))
    (φ:LaurentRing (T B.L) b→ₐ[T B.L]T Mero.M),Function.Injective φ ∧
    (∀a:Row b,φ (single a 1)=emb Mero.M (∏i,(arcExp B.η B.hol (z i))^(a i))) ∧
    (∀p:B.L[X],δ (inc p)=inc (pder B.δ p)) ∧
    (∀p:Mero.M[X],D (inc p)=inc (pder (B.scale • Mero.D) p)) ∧
    (∀k:T B.L,D (algebraMap (T B.L) (T Mero.M) k)=algebraMap _ _ (δ k)) ∧
    (∀x:T Mero.M,D x=0→∃y:T ℂ,x=algebraMap _ _ y) ∧
    (∀a:Row b,∃r:T B.L,D (φ (single a 1))=algebraMap (T B.L) (T Mero.M) r*φ (single a 1)) ∧
    ∀G H:LaurentRing (T B.L) b,Irreducible G→¬G∣H→∃C m₀:ℕ,∀M≥m₀,∃q:RealizedResidual δ D φ G H M,
      ∀μ∈q.residual.coeff.support,(∀j,μ j≤0) ∧ (∑j,|μ j|)*(M+1:ℕ)≤C*(q.k.h*q.e.l)
theorem bank_with_jets (B:DifferentialLeaf R)(z:Fin b→R)
    (ind:AlgebraicIndependent B.L (fun i=>arcExp B.η B.hol (z i))):WithJet B z:=by
  classical
  let ψ:=IsScalarTower.toAlgHom ℂ B.L Mero.M
  letI:=timeAlgebra (Algebra.ofId ℂ B.L)
  letI:=timeAlgebra (Algebra.ofId ℂ Mero.M)
  letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  letI:IsScalarTower (T ℂ) (T B.L) (T Mero.M):=time_tower (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  let d:=B.scale • Mero.D
  have com(c:B.L):d (ψ c)=ψ (B.δ c):=B.compatible c
  obtain ⟨Δ,rd⟩:=time_derivation B.δ
  obtain ⟨D,rf⟩:=time_derivation d
  let Δ':=clockDerivation Δ (kills_time B.δ Δ rd)
  let D':=clockDerivation D (kills_time d D rf)
  let y(i):=arcExp B.η B.hol (z i)
  have ne(i):y i≠0:=arcExp_ne B.η B.hol (z i) 
  obtain ⟨φ,inj,mon⟩:=clock_leg_injective y ne ind
  have compat(c:T B.L):D' (algebraMap (T B.L) (T Mero.M) c)=algebraMap _ _ (Δ' c):=
    time_natural ψ B.δ d com Δ D rd rf c
  have const(c:T Mero.M)(hz:D' c=0):∃v:T ℂ,c=algebraMap _ _ v:=
    constants_time d (fun v zero=>(Mero.constants_exact v).mp ((mul_eq_zero.mp zero).resolve_left B.nonzero)) D rf _ hz
  have tags (a:Row b):∃r:T B.L,D' (φ (single a 1))=algebraMap (T B.L) (T Mero.M) r*φ (single a 1):=by
    let g(i):B.L:=B.δ (B.coeff (fracIn (z i)))
    have log(i):d (y i)=algebraMap B.L Mero.M (g i)*y i:=by
      change B.scale*Mero.D (arcExp _ _ _)=_*_
      rw [arcExp_diff]
      have ev:=B.compatible (B.coeff (fracIn (z i)))
      rw [show ((B.coeff (fracIn (z i)):B.L):Mero.M)=arcHom _ _ (z i) from B.read _] at ev
      change _=(B.δ (B.coeff (fracIn (z i))):Mero.M)*y i
      rw [←ev];ring
    let v:B.L:=∑i,(a i:B.L)*g i
    let Y:=∏i,y i^(a i)
    have lv:d Y=ψ v*Y:=by
      have lk:=leg_log d y ne g log a
      have t:leg (L:=B.L) y ne (single a 1)=Y:=by rw [leg,lift_single,one_smul];rfl
      rw [t] at lk;exact lk
    refine ⟨emb B.L v,?_⟩
    have id0:φ (single a 1)=emb Mero.M Y:=mon a
    trans D' (emb Mero.M Y)
    · exact congrArg D' id0
    rw [id0];change D (inc (C Y))=mapTime ψ (inc (C v))*inc (C Y)
    rw [rf,pder_C,lv,map_inc,Polynomial.map_C]
    change algebraMap Mero.M[X] (T Mero.M) (C (ψ v*Y))=_;rw [map_mul,map_mul];rfl
  refine ⟨Δ',D',φ,inj,mon,rd,rf,compat,const,tags,?_⟩
  exact fun G H gi nd=>small_realized_residual Δ' D' compat const φ inj tags G H gi nd

end EAC.ResultI.Weighted15.Leaf16.Clock
end
