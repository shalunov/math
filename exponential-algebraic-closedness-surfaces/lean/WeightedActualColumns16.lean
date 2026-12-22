module
public import WeightedColumnIdentity16
public import WeightedLeafProducts16
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

open Count.HP.Path.Relative.Slab
variable {F E:Type} [Field F] [Field E] [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
theorem columns_independent {M d:ℕ}{G R:LaurentRing K b}(k:PairBank G R M)
    (e:Expansion F (bankCoeffs k) d)(φ:LaurentRing K b→ₐ[K]E)(inj:Function.Injective φ):
    LinearIndependent F (fun p:Fin k.h×Fin e.l=>algebraMap K E (e.β p.2)*φ (k.H p.1)):=by
  classical
  have hind:LinearIndependent K (φ ∘ k.H):=k.ind.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr inj)
  apply Fintype.linearIndependent_iff.mpr;intro w hz
  let u:=fun i=>∑j,w (i,j) • e.β j
  have he:∑i,u i • (φ ∘ k.H) i=0:=by
    rw [Fintype.sum_prod_type] at hz
    simpa only [u,Algebra.smul_def,map_sum,map_mul,IsScalarTower.algebraMap_apply F K E,
      Finset.sum_mul,mul_assoc,Function.comp_apply] using hz
  rintro ⟨i,j⟩
  exact Fintype.linearIndependent_iff.mp e.ind _ (Fintype.linearIndependent_iff.mp hind _ he i) j

theorem true_columns_independent {M d:ℕ}{G R:LaurentRing K b}(k:PairBank G R M)
    (e:Expansion F (bankCoeffs k) d)(y:Fin b→E)(ny:∀i,y i≠0)(ai:AlgebraicIndependent K y):
    LinearIndependent F (fun p:Fin k.h×Fin e.l=>algebraMap K E (e.β p.2)*Leaf16.leg (L:=K) y ny (k.H p.1)):=
  columns_independent k e _ (Leaf16.leg_inj y ny ai)
end EAC.ResultI.Weighted15.Wronskian16
end
