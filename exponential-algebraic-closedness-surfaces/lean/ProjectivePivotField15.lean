module
public import ProjectivePivotComponent15
public import StrictAffineDegree14
public import Mathlib.FieldTheory.IsAlgClosed.Basic
@[expose] public section
noncomputable section
open Set IntermediateField
namespace EAC.ResultI.Pivot15
open Return14 StrictInitial
variable {n:ℕ} {X:Set (Vec n)} {V:Set (Point n)}
/-- This uses the residue field of the *actual* chosen irreducible component
of the projectivized fibre. At least one of its normalized coordinates is
transcendental over the base field, independently of the choice of pivot. -/
theorem generic_direction (h:InitialComponent V X) (a:Fin n) (some:∃x∈X,x a≠0) :
    let Y:=StrictInitial.chart X a
    letI : (coordIdeal Y).IsPrime:=coordPrime Y (chart_prime h.2.1 h.2.2.2.2.2 a some)
    let w:=fun j=>algebraMap (CoordRing Y) (FractionRing (CoordRing Y)) (variableAt Y j)
    w a=1 ∧ ∃b, w b≠0 ∧ Transcendental ℂ (w b/w a) := by
  classical
  let Y:=StrictInitial.chart X a
  have prime:=chart_prime h.2.1 h.2.2.2.2.2 a some
  letI : (coordIdeal Y).IsPrime:=coordPrime Y prime
  let R:=CoordRing Y
  let L:=FractionRing R
  let w:=fun j=>algebraMap R L (variableAt Y j)
  have unit:variableAt Y a=1:=by
    apply sub_eq_zero.mp;apply points_separate
    intro y hy;simp only [map_sub,map_one,atPoint_var];exact sub_eq_zero.mpr hy.2
  have wa:w a=1:=by simp only [w,unit,map_one]
  refine ⟨wa,?_⟩
  change ∃b,w b≠0 ∧ Transcendental ℂ (w b/w a)
  simp only [wa,div_one]
  by_contra! nope
  have alg (b):IsAlgebraic ℂ (w b):=by
    by_cases z:w b=0
    · rw [z];exact isAlgebraic_zero
    exact not_not.mp (nope b z)
  have const (b):∃c:ℂ,algebraMap ℂ L c=w b:=by
    letI : Algebra.IsAlgebraic ℂ ℂ⟮w b⟯:=IntermediateField.isAlgebraic_adjoin_simple (alg b).isIntegral
    have bot : ℂ⟮w b⟯=⊥:=ℂ⟮w b⟯.eq_bot_of_isAlgClosed_of_isAlgebraic
    have hit:=IntermediateField.mem_adjoin_simple_self ℂ (w b);rwa [bot] at hit
  choose c hc using const
  have val (b):algebraMap ℂ R (c b)=variableAt Y b:=by
    apply IsFractionRing.injective R L
    simpa only [←IsScalarTower.algebraMap_apply] using hc b
  have raw (y:Vec n) (hy:y∈Y) (b:Fin n):y b=c b:=by
    have eq:=congrArg (atPoint Y y hy) (val b)
    change atPoint Y y hy (algebraMap ℂ (CoordRing Y) (c b))=atPoint Y y hy (variableAt Y b) at eq
    rw [AlgHom.commutes,atPoint_var] at eq
    exact eq.symm
  exact chart_moving h a some (fun x hx y hy=>funext (fun j=>(raw x hx j).trans (raw y hy j).symm))
end EAC.ResultI.Pivot15
end
