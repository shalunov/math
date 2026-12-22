module
public import StrictChartDerivations15
public import Mathlib.Algebra.TrivSqZeroExt.Basic
@[expose] public section
noncomputable section
namespace EAC.ResultI.Weighted15.Leaf16.First
open TrivSqZeroExt nonZeroDivisors
variable {k A F:Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]

/-- Extend actual analytic partial derivatives to arbitrary quotients of
holomorphic germs, without selecting denominators or assuming a differential
structure on their fraction field. -/
theorem fraction_derivation (D:Derivation k A A) :
    ∃δ:Derivation k F F,∀x,δ (algebraMap A F x)=algebraMap A F (D x) := by
  let j : A→ₐ[k]TrivSqZeroExt F F:={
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
      ext <;> simp [←IsScalarTower.algebraMap_apply k A F]}
  have units (a:nonZeroDivisors A):IsUnit (j a):=by
    apply isUnit_iff_isUnit_fst.mpr
    exact IsLocalization.map_units (M:=nonZeroDivisors A) F a
  let J:F→ₐ[k]TrivSqZeroExt F F:=IsLocalization.liftAlgHom units
  have val (x:A):J (algebraMap A F x)=j x:=IsLocalization.lift_eq (g:=j.toRingHom) units x
  have ft (x:F):(J x).fst=x:=by
    let fst:TrivSqZeroExt F F→ₐ[k]F:=fstHom k F F
    have e:(fst.comp J).toRingHom=RingHom.id F:=by
      apply IsLocalization.ringHom_ext (nonZeroDivisors A);ext a
      change (J (algebraMap A F a)).fst=algebraMap A F a
      rw [val];rfl
    exact RingHom.congr_fun e x
  let δ:Derivation k F F:=Derivation.mk' (((sndHom F F).restrictScalars k).comp J.toLinearMap) (by
    intro x y
    change (J (x*y)).snd=x*(J y).snd+y*(J x).snd
    rw [map_mul,snd_mul,ft,ft];change _+ (J x).snd*y = _;rw [mul_comm (J x).snd];rfl)
  exact ⟨δ,fun x=>congrArg TrivSqZeroExt.snd (val x)⟩

end EAC.ResultI.Weighted15.Leaf16.First
end

