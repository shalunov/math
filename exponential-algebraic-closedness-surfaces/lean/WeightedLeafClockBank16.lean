module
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
def Both (B:DifferentialLeaf R)(z:Fin b→R):Prop:=
  letI:=timeAlgebra (Algebra.ofId ℂ B.L)
  letI:=timeAlgebra (Algebra.ofId ℂ Mero.M)
  letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  letI:IsScalarTower (T ℂ) (T B.L) (T Mero.M):=time_tower (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  ∃(δ:Derivation (T ℂ) (T B.L) (T B.L))(D:Derivation (T ℂ) (T Mero.M) (T Mero.M))
    (φ:LaurentRing (T B.L) b→ₐ[T B.L]T Mero.M),Function.Injective φ ∧
    (∀a:Row b,φ (single a 1)=emb Mero.M (∏i,(arcExp B.η B.hol (z i))^(a i))) ∧
    ∀G H:LaurentRing (T B.L) b,Irreducible G→¬G∣H→∃C m₀:ℕ,∀M≥m₀,∃q:RealizedResidual δ D φ G H M,
      ∀μ∈q.residual.coeff.support,(∀j,μ j≤0) ∧ (∑j,|μ j|)*(M+1:ℕ)≤C*(q.k.h*q.e.l)
theorem pder_C {L:Type}[Field L][Algebra ℂ L](d:Derivation ℂ L L)(v:L):pder d (C v)=C (d v):=by
  ext i;rw [pder_coeff,coeff_C,coeff_C];split <;> simp_all
theorem clock_bank (B:DifferentialLeaf R)(z:Fin b→R)
    (ind:AlgebraicIndependent B.L (fun i=>arcExp B.η B.hol (z i))):Both B z:=by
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
  refine ⟨Δ',D',φ,inj,mon,?_⟩;intro G H gi nd
  have compat(c:T B.L):D' (algebraMap (T B.L) (T Mero.M) c)=algebraMap _ _ (Δ' c):=
    time_natural ψ B.δ d com Δ D rd rf c
  have const(c:T Mero.M)(hz:D' c=0):∃v:T ℂ,c=algebraMap _ _ v:=
    constants_time d (fun v zero=>(Mero.constants_exact v).mp ((mul_eq_zero.mp zero).resolve_left B.nonzero)) D rf _ hz
  apply small_realized_residual Δ' D' compat const φ inj _ G H gi nd
  intro a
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
end EAC.ResultI.Weighted15.Leaf16.Clock
end
