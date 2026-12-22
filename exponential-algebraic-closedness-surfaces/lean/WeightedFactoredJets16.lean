module
public import WeightedLeafResidual16
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

open Count.HP.Path.Relative.Slab
variable {F E:Type} [Field F] [Field E] [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
theorem jet_minor {N:ℕ}(δ:Derivation F K K)(D:Derivation F E E)
    (compat:∀z:K,D (algebraMap K E z)=algebraMap K E (δ z))
    (constants:∀z:E,D z=0→∃a:F,z=algebraMap F E a)
    (φ:LaurentRing K b→ₐ[K]E)(inj:Function.Injective φ)
    (α:Fin N→Fin b→ℤ)(ai:Function.Injective α)(γ r:Fin N→K)(nz:∀i,γ i≠0)
    (log:∀i,D (φ (single (α i) 1))=algebraMap K E (r i)*φ (single (α i) 1)):
    Matrix.det (fun i (j:Fin N)=>jet δ (r i) (γ i) j.val)≠0:=by
  let t:=fun i=>φ (AddMonoidAlgebra.single (α i) 1)
  let z:=fun i=>algebraMap K E (γ i)*t i
  let A:Matrix (Fin N) (Fin N) K:=fun i j=>jet δ (r i) (γ i) j.val
  have li:LinearIndependent K (fun i=>AddMonoidAlgebra.single (α i) (1:K)):=(basis _ K).linearIndependent.comp α ai
  have ti:LinearIndependent K t:=li.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr inj)
  let gu:=fun i=>Units.mk0 (γ i) (nz i)
  have zi:LinearIndependent K z:=by
    have eq:z=gu • t:=by funext i;change (algebraMap K E) (γ i) * t i=(γ i) • t i;rw [Algebra.smul_def]
    rw [eq];exact ti.units_smul gu
  have fi:LinearIndependent F z:=zi.restrict_scalars (by simpa [Algebra.smul_def] using (algebraMap F K).injective)
  have wt:=wronskian_nonsingular D constants z fi
  have ma:ordinaryWronskian D z=fun i j=>t i*(algebraMap K E (A i j)):=by
    ext i j;change D^[j.val] (algebraMap K E (γ i)*t i)=_
    rw [factored_jet δ D compat (r i) (γ i) (t i) (log i) j.val,mul_comm]
  intro hz
  apply wt;rw [ma];change Matrix.det (Matrix.of fun i j=>t i*((algebraMap K E).mapMatrix A) i j)=0
  rw [Matrix.det_mul_column,←RingHom.map_det,hz,map_zero,mul_zero]
end EAC.ResultI.Weighted15.Wronskian16
end
