module
public import TropicalCurveConnected15
public import StrictAnalyticImmersion14
@[expose] public section
noncomputable section
open Set Metric Filter Topology Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Curve15
open Normal14
theorem scalar_discriminant (p : Polynomial (Polynomial ℂ)) (hp : Irreducible p)
    (hd : p.natDegree ≠ 0) :
    ∃ D : (Polynomial ℂ), D ≠ 0 ∧ ∃ a b : Polynomial (Polynomial ℂ),
      a*p + b*p.derivative = C D := by
  classical
  let K := FractionRing (Polynomial ℂ)
  let μ := algebraMap (Polynomial ℂ) K
  have hmu : Function.Injective μ := IsFractionRing.injective _ _
  have hir : Irreducible (p.map μ) :=
    ((hp.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map (K := K)).mp hp
  obtain ⟨a,b,hbez⟩ := hir.separable
  obtain ⟨d,hd',a',ha⟩ := clear_polynomial (R := (Polynomial ℂ)) a
  obtain ⟨e,he,b',hb⟩ := clear_polynomial (R := (Polynomial ℂ)) b
  change a'.map μ = C (μ d) * a at ha
  change b'.map μ = C (μ e) * b at hb
  refine ⟨d*e,mul_ne_zero hd' he,C e * a',C d * b',?_⟩
  apply Polynomial.map_injective μ hmu
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    ha,hb,← derivative_map, map_mul]
  change C (μ e) * (C (μ d) * a) * p.map μ + C (μ d) * (C (μ e) * b) * (p.map μ).derivative = _
  calc
    _ = (C (μ d) * C (μ e)) * (a * p.map μ + b * (p.map μ).derivative) := by ring
    _ = _ := by rw [hbez,mul_one]


/-- One open disk-complement in the parameter line avoids *all*
ramification and any further finite bank of requested denominators. -/
theorem regular_base (P:PlaneEq) (ir:Irreducible P) (degree:0<P.natDegree)
    (e:Polynomial ℂ) (ne:e≠0):
    ∃h:Polynomial ℂ,h≠0 ∧ ∀x,h.eval x≠0 → e.eval x≠0 ∧
      ∀y,(slice P x).eval y=0→(slice P x).derivative.eval y≠0:=by
  obtain ⟨D,dn,A,B,bez⟩:=scalar_discriminant P ir degree.ne'
  refine ⟨D*e,mul_ne_zero dn ne,?_⟩
  intro x hx
  rw [eval_mul] at hx
  refine ⟨right_ne_zero_of_mul hx,?_⟩
  intro y hy hz
  have eq:=congrArg (fun p:PlaneEq=>(slice p x).eval y) bez
  change (eval y (Polynomial.map (evalRingHom x) (A*P+B*P.derivative))) = _ at eq
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.eval_add,Polynomial.eval_mul,←derivative_map] at eq
  change _*(slice P x).eval y+_*(slice P x).derivative.eval y= _ at eq
  rw [hy,hz,mul_zero,mul_zero,add_zero] at eq
  apply left_ne_zero_of_mul hx
  simpa [slice] using eq.symm

variable {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S]
    [Algebra (Polynomial ℂ) S] [IsScalarTower ℂ (Polynomial ℂ) S]
    [FaithfulSMul (Polynomial ℂ) S] [Algebra.IsIntegral (Polynomial ℂ) S]
    [Algebra.FiniteType ℂ S]

def evalAt (x:ℂ):Polynomial ℂ →ₐ[ℂ] ℂ:=Polynomial.aeval x
theorem evalAt_apply (x:ℂ) (Q:Polynomial ℂ):evalAt x Q=Q.eval x:=by simp [evalAt,aeval_def]

omit [IsDomain S] [FaithfulSMul (Polynomial ℂ) S] [Algebra.IsIntegral (Polynomial ℂ) S] [Algebra.FiniteType ℂ S] in
theorem lift_over (τ:S→ₐ[ℂ]ℂ):overPlace (evalAt (τ (algebraMap (Polynomial ℂ) S X))) τ:=by
  let g:=τ.comp (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) S)
  have eq:g=evalAt (τ (algebraMap (Polynomial ℂ) S X)):=Polynomial.algHom_ext (by simp [g,evalAt])
  exact fun q=>DFunLike.congr_fun eq q

omit [IsDomain S] [IsScalarTower ℂ (Polynomial ℂ) S] [FaithfulSMul (Polynomial ℂ) S] [Algebra.IsIntegral (Polynomial ℂ) S] [Algebra.FiniteType ℂ S] in
theorem value_plane {τ:S→ₐ[ℂ]ℂ} {x:ℂ} (o:overPlace (evalAt x) τ) (p:PlaneEq) (w:S):
      τ (aeval w p)=(slice p x).eval (τ w):=by
  have comm : (algebraMap ℂ ℂ).comp (evalRingHom x) = τ.toRingHom.comp (algebraMap (Polynomial ℂ) S):=
    RingHom.ext fun q=>(evalAt_apply x q).symm.trans (o q).symm
  exact map_aeval_eq_aeval_map comm p w

end EAC.ResultI.StrictCone.Curve15
end
