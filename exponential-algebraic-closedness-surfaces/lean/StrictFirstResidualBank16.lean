module
public import StrictOriginalFirstCurve16
public import StrictFirstOldField16
public import ECCountPriorFirstStage16
public import ECCountClockFactors16
@[expose] public section
noncomputable section
open Set Algebra Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Block16 Leaf16.Clock Wronskian16
variable {F K:Type} [Field F] [Field K] [Algebra F K] {k n:ℕ}{V:Set (Point n)}
def FirstBank (F K:Type)[Field F][Field K][Algebra F K](u:K)(arg:Row k→+K):Prop:=
  ∃(δ:Derivation F K K)(D:Derivation F (LF K k) (LF K k)),δ u=1 ∧
    (∀p:LaurentRing K k,D (liftL p)=liftL (twisted δ (weight δ arg) p)) ∧
    ∀G R:LaurentRing K k,Irreducible G→(¬G∣R)→∃C d₀:ℕ,∀d≥d₀,
      ∃q:RealizedResidual δ D (IsScalarTower.toAlgHom K (LaurentRing K k) (LF K k)) G R d,
        ∀μ∈q.residual.coeff.support,(∀j,μ j≤0) ∧ (∑j,|μ j|)*(d+1:ℕ)≤C*(q.k.h*q.e.l)
theorem HasSystem.bank {u:K}{arg:Row k→+K}(sys:HasSystem F K u arg):FirstBank F K u arg:=by
  obtain ⟨δ,D,unit,der,corr,cst,log⟩:=sys
  refine ⟨δ,D,unit,der,?_⟩
  exact small_realized_residual δ D corr cst _ (IsFractionRing.injective _ _) (fun j=>⟨_,log j⟩)
def clockEquiv {J H:Type}[Field J][Field H][Algebra ℂ J][Algebra ℂ H](e:J≃ₐ[ℂ]H):Clock.T J≃ₐ[ℂ]Clock.T H:=
  IsFractionRing.algEquivOfAlgEquiv (Polynomial.mapAlgEquiv e)
def changedClock {J H:Type}[Field J][Field H][Algebra ℂ J][Algebra ℂ H](e:J≃ₐ[ℂ]H)(k:ℕ):
    LaurentRing (Clock.T J) k≃+*LaurentRing (Clock.T H) k:=mapRingEquiv _ (clockEquiv e).toRingEquiv
end EAC.ResultI.Weighted15.Leaf16.First
end
