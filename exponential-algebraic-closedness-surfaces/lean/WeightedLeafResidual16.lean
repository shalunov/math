module
public import WeightedResidualBank16
public import WeightedRationalSpeed16
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

open Count.HP.Path.Relative.Slab StrictCone
variable {F E:Type} [Field F] [Field E] [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
theorem leg_log (D:Derivation F E E)(y:Fin b→E)(ne:∀i,y i≠0)
    (g:Fin b→K)(log:∀j,D (y j)=algebraMap K E (g j)*y j)(a:Fin b→ℤ):
    D (Leaf16.leg (L:=K) y ne (single a 1))=
      algebraMap K E (∑j,(a j:K)*g j)*Leaf16.leg (L:=K) y ne (single a 1):=by
  have ev:Leaf16.leg (L:=K) y ne (single a 1)=∏j,y j^(a j):=by rw [Leaf16.leg,lift_single,one_smul];rfl
  rw [ev]
  have powr (i:Fin b):D (y i^a i)=algebraMap K E ((a i:K)*g i)*y i^a i:=by
    rw [Derivation.leibniz_zpow,log,map_mul,map_intCast]
    simp only [smul_eq_mul,zsmul_eq_mul,zpow_sub₀ (ne i),zpow_one]
    field_simp [ne i]
  suffices ∀s:Finset (Fin b),D (∏j∈s,y j^a j)=algebraMap K E (∑j∈s,(a j:K)*g j)*(∏j∈s,y j^a j) from this _
  intro s;induction s using Finset.induction_on with
  | empty=>simp
  | @insert j s jn ih=>rw [prod_insert jn,sum_insert jn,map_add,Derivation.leibniz,powr,ih];simp only [smul_eq_mul];ring

theorem meromorphic_residual (L:IntermediateField ℂ Mero.M)
    (δ:Derivation ℂ L L)(a:Mero.M)(an:a≠0)
    (compat:∀z:L,a*Mero.D (z:Mero.M)=(δ z).val)
    (y:Fin b→Mero.M)(ne:∀i,y i≠0)(ai:AlgebraicIndependent L y)
    (g:Fin b→L)(log:∀i,a*Mero.D (y i)=(g i).val*y i)
    (G R:LaurentRing L b)(gi:Irreducible G)(nd:¬G∣R):
    ∃C m₀:ℕ,∀M≥m₀,∃q:RealizedResidual δ (a • Mero.D) (Leaf16.leg (L:=L) y ne) G R M,
      (∀μ∈q.residual.coeff.support,(∀j,μ j≤0) ∧ (∑j,|μ j|)*(M+1:ℕ)≤C*(q.k.h*q.e.l)) ∧
      let φ:=Leaf16.leg (L:=L) y ne
      φ q.residual=(φ (single q.offset 1)*a^(∑i:Fin (q.k.h*q.e.l),i.val))*
        Matrix.det (ordinaryWronskian Mero.D fun i=>
          (q.e.β (q.ix i).2).val*φ (q.k.H (q.ix i).1)):=by
  let D:=a • Mero.D
  obtain ⟨C,m₀,h⟩:=small_realized_residual δ D compat
    (fun z hz=> (Mero.constants_exact z).mp ((mul_eq_zero.mp hz).resolve_left an))
    (Leaf16.leg (L:=L) y ne) (Leaf16.leg_inj y ne ai)
    (fun r=>⟨_,leg_log D y ne g log r⟩) G R gi nd
  refine ⟨C,m₀,fun M hM=>?_⟩;obtain ⟨q,qh⟩:=h M hM
  refine ⟨q,qh,?_⟩
  dsimp only
  rw [q.wr,wronskian_speed,mul_assoc];rfl
end EAC.ResultI.Weighted15.Wronskian16
end
