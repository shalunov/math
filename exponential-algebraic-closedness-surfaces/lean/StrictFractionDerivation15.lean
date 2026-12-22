module
public import StrictChartDerivations15
public import Mathlib.Algebra.TrivSqZeroExt.Basic
@[expose] public section
noncomputable section
namespace EAC.ResultI.StrictCone.Freeze15
open TrivSqZeroExt nonZeroDivisors
variable {A F:Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
  [Field F] [Algebra ℂ F] [Algebra A F] [IsScalarTower ℂ A F] [IsFractionRing A F]

/-- Extend actual analytic partial derivatives to arbitrary quotients of
holomorphic germs, without selecting denominators or assuming a differential
structure on their fraction field. -/
theorem fraction_derivation (D:Derivation ℂ A A) :
    ∃δ:Derivation ℂ F F,∀x,δ (algebraMap A F x)=algebraMap A F (D x) := by
  let j : A→ₐ[ℂ]TrivSqZeroExt F F:={
    toFun:=fun a=>(algebraMap A F a,algebraMap A F (D a))
    map_one':=by ext <;> simp [Derivation.map_one_eq_zero]
    map_zero':=by ext <;> simp
    map_add':=by
      intro a b;ext
      · exact map_add _ _ _
      · exact (congrArg (algebraMap A F) (map_add D a b)).trans (map_add _ _ _)
    map_mul':=by
      intro a b;ext
      · exact map_mul _ _ _
      · change (algebraMap A F) (D (a*b)) = algebraMap A F a * algebraMap A F (D b)+algebraMap A F (D a)*algebraMap A F b
        simp [D.leibniz,smul_eq_mul,mul_comm]
    commutes':=by
      intro x
      rw [TrivSqZeroExt.algebraMap_eq_inl']
      ext <;> simp [←IsScalarTower.algebraMap_apply ℂ A F]}
  have units (a:nonZeroDivisors A):IsUnit (j a):=by
    apply isUnit_iff_isUnit_fst.mpr
    exact IsLocalization.map_units (M:=nonZeroDivisors A) F a
  let J:F→ₐ[ℂ]TrivSqZeroExt F F:=IsLocalization.liftAlgHom units
  have val (x:A):J (algebraMap A F x)=j x:=IsLocalization.lift_eq (g:=j.toRingHom) units x
  have ft (x:F):(J x).fst=x:=by
    let fst:TrivSqZeroExt F F→ₐ[ℂ]F:=fstHom ℂ F F
    have e:(fst.comp J).toRingHom=RingHom.id F:=by
      apply IsLocalization.ringHom_ext (nonZeroDivisors A);ext a
      change (J (algebraMap A F a)).fst=algebraMap A F a
      rw [val];rfl
    exact RingHom.congr_fun e x
  let δ:Derivation ℂ F F:=Derivation.mk' (((sndHom F F).restrictScalars ℂ).comp J.toLinearMap) (by
    intro x y
    change (J (x*y)).snd=x*(J y).snd+y*(J x).snd
    rw [map_mul,snd_mul,ft,ft];change _+ (J x).snd*y = _;rw [mul_comm (J x).snd];rfl)
  exact ⟨δ,fun x=>congrArg TrivSqZeroExt.snd (val x)⟩

end EAC.ResultI.StrictCone.Freeze15
end
