module
public import StrictPrimitiveCoordinate15
public import StrictNormalFibres14
public import StrictNormalRoots14
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
open scoped Classical
namespace EAC.ResultI.Normal14
variable {d : ℕ} {S : Type} [CommRing S] [IsDomain S] [Algebra ℂ S]
  [Algebra (BP d) S] [IsScalarTower ℂ (BP d) S] [FaithfulSMul (BP d) S]
  [Algebra.IsIntegral (BP d) S] [Algebra.FiniteType ℂ S]

def height (p : Polynomial (BP d)) (v : Vec d × ℂ) := (spec p v.1).eval v.2

theorem analytic_height (p : Polynomial (BP d)) (v : Vec d × ℂ) :
    AnalyticAt ℂ (height p) v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    change AnalyticAt ℂ (fun w : Vec d × ℂ => (spec (p+q) w.1).eval w.2) v
    simpa only [height,spec,Polynomial.map_add,Polynomial.eval_add,Pi.add_def] using hp.add hq
  | monomial k c =>
    change AnalyticAt ℂ (fun w : Vec d × ℂ => (spec ((monomial k) c) w.1).eval w.2) v
    have a := (StrictCone.polynomial_analytic c v.1).comp (analyticAt_fst (𝕜 := ℂ) (p := v))
    have b : AnalyticAt ℂ (fun z : Vec d × ℂ => z.2^k) v := analyticAt_snd.pow _
    simpa only [height,spec,Polynomial.map_monomial,Polynomial.eval_monomial,Pi.mul_def,Function.comp_def] using a.mul b

def baseValue (τ : S →ₐ[ℂ] ℂ) : Vec d := fun i => τ (algebraMap (BP d) S (MvPolynomial.X i))

theorem over_baseValue (τ : S →ₐ[ℂ] ℂ) : overPlace (MvPolynomial.aeval (R := ℂ) (baseValue (d := d) τ)) τ := by
  let f := τ.comp (IsScalarTower.toAlgHom ℂ (BP d) S)
  have orig : f = MvPolynomial.aeval (R := ℂ) (baseValue (d := d) τ) :=
    MvPolynomial.algHom_ext (fun i => by rw [MvPolynomial.aeval_X]; rfl)
  exact fun v => DFunLike.congr_fun orig v

theorem height_place {v : Vec d} {τ : S →ₐ[ℂ] ℂ} (e : overPlace (MvPolynomial.aeval (R := ℂ) v) τ)
    (p : Polynomial (BP d)) (w : S) : τ (aeval w p) = height p (v,τ w) := by
  have comm : (algebraMap ℂ ℂ).comp (MvPolynomial.eval v) = τ.toRingHom.comp (algebraMap (BP d) S) :=
    RingHom.ext fun u => (e u).symm
  exact map_aeval_eq_aeval_map comm p w

/-- A single nonempty algebraic principal open supports genuine complex
    holomorphic coordinate sheets at EVERY good closed point of EVERY finite
    integral normalization. Each nearby value is realized by a real place of
    the original algebra, not by a spurious branch of the defining eliminant. -/
theorem normalized_analytic_places {ι : Type} [Fintype ι] (z : ι → S) :
    ∃ a : S, a ≠ 0 ∧ ∀ τ : S →ₐ[ℂ] ℂ, τ a ≠ 0 →
      ∃ g : Vec d → ι → ℂ, (∀ i, AnalyticAt ℂ (fun x => g x i) (baseValue (d := d) τ)) ∧
      (∀ i, g (baseValue (d := d) τ) i = τ (z i)) ∧ ∀ᶠ x in 𝓝 (baseValue (d := d) τ),
        ∃ ω : S →ₐ[ℂ] ℂ, overPlace (MvPolynomial.aeval (R := ℂ) x) ω ∧ ∀ i, ω (z i) = g x i := by
  classical
  let _ : Algebra.FiniteType (BP d) S := .of_restrictScalars_finiteType ℂ _ _
  let _ : Module.Finite (BP d) S := Algebra.IsIntegral.finite
  obtain ⟨w,coord⟩ := primitive_coordinate_form (R := BP d) (S := S)
  choose c cn p rel using fun i => coord (z i)
  let m := minpoly (BP d) w
  let der := aeval w m.derivative
  have nd : der ≠ 0 := primitive_minpoly_simple w
  let a := der * ∏ i, algebraMap (BP d) S (c i)
  have good : a ≠ 0 := mul_ne_zero nd (Finset.prod_ne_zero_iff.mpr (fun i _ => by
    simpa only [map_zero] using (FaithfulSMul.algebraMap_injective (BP d) S).ne (cn i)))
  refine ⟨a,good,?_⟩
  intro τ ht
  let u := baseValue (d := d) τ
  have over := over_baseValue (d := d) τ
  change τ (der * ∏ i,_) ≠ 0 at ht
  rw [map_mul,map_prod] at ht
  have nden (i : ι) : MvPolynomial.eval u (c i) ≠ 0 :=
    (over (c i)) ▸ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) i (Finset.mem_univ _))
  have sn : (spec m u).derivative.eval (τ w) ≠ 0 := by
    rw [spec,derivative_map]
    intro e
    exact (left_ne_zero_of_mul ht) ((height_place over m.derivative w).trans e)
  have root : height m (u,τ w) = 0 :=
    (height_place over m w).symm.trans ((congrArg τ (minpoly.aeval (BP d) w)).trans (map_zero τ))
  obtain ⟨s,an,su,sol,_⟩ := StrictCone.analytic_simple_branch (analytic_height m (u,τ w)) root ((spec m u).hasDerivAt _) sn
  let g (v : Vec d) (i : ι) := height (p i) (v,s v) / MvPolynomial.eval v (c i)
  have reg (v : Vec d) {ω : S →ₐ[ℂ] ℂ} (o : overPlace (MvPolynomial.aeval v) ω)
      (eq : ω w = s v) (i) (hn : MvPolynomial.eval v (c i) ≠ 0) : ω (z i) = g v i := by
    apply (eq_div_iff hn).mpr
    have hh := congrArg ω (rel i)
    rw [map_mul,o, height_place o,eq] at hh
    exact (mul_comm ..).trans hh
  have numAna (i : ι) : AnalyticAt ℂ (fun v : Vec d => height (p i) (v,s v)) u :=
    AnalyticAt.comp (g := height (p i)) (f := fun v : Vec d => (v,s v)) (analytic_height (p i) (u,s u)) (show AnalyticAt ℂ (fun v : Vec d => (v,s v)) u from analyticAt_id.prod an)
  refine ⟨g,fun i => (numAna i).div
      (StrictCone.polynomial_analytic (c i) u) (nden i),
    fun i => (reg u over su.symm i (nden i)).symm,?_⟩
  have keep (i) := (StrictCone.polynomial_analytic (c i) u).continuousAt.eventually_ne (nden i)
  filter_upwards [sol,eventually_all.mpr keep] with v hv hden
  obtain ⟨ω,o,eq⟩ := lift_minroot w (MvPolynomial.aeval (R := ℂ) v) (s v)
    ((Polynomial.eval₂_eq_eval_map _).trans hv)
  exact ⟨ω,o,fun i => reg v o eq i (hden i)⟩

end EAC.ResultI.Normal14
end
