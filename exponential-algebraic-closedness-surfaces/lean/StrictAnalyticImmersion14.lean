module
public import StrictFibreImmersion14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Algebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Normal14
open Count.HP.Path.Relative
variable {n d : ℕ} {V W : Set (Point n)} {R : Point n → Prop}

def AnalyticImmersionAt (d : ℕ) (V : Set (Point n)) (p : Point n) :=
  ∃ φ : Vec d → Point n, φ 0=p ∧ AnalyticAt ℂ φ 0 ∧ (∀ᶠ w in 𝓝 0, φ w∈V) ∧
    Function.Injective (fderiv ℂ φ 0)

/-- Translate an analytic section to an immersion based at zero. An actual
local left inverse forces injectivity of its complex Fréchet derivative. -/
theorem analytic_immersion_of_section (hc : Vec d → Point n) (π : Point n → Vec d)
    {u : Vec d} (analytic : AnalyticAt ℂ hc u) (diff : Differentiable ℂ π)
    (inV : ∀ᶠ v in 𝓝 u,hc v ∈ V) (inv : ∀ᶠ v in 𝓝 u,π (hc v)=v) : AnalyticImmersionAt d V (hc u) := by
  let f (w : Vec d) := hc (w+u)
  have tr : HasFDerivAt (fun w : Vec d=>w+u) (ContinuousLinearMap.id ℂ _) 0 := (hasFDerivAt_id _).add_const _
  have tran : Tendsto (fun w : Vec d=>w+u) (𝓝 0) (𝓝 u) := by simpa using tr.continuousAt.tendsto
  have df : AnalyticAt ℂ f 0 := by
    exact analytic.comp_of_eq (f := fun w : Vec d=>w+u) (analyticAt_id.add analyticAt_const) (zero_add _)
  have eq : π ∘ f =ᶠ[𝓝 (0:Vec d)] (fun w=>w+u) := tran.eventually inv
  have ident := ((diff (f 0)).hasFDerivAt.comp 0 df.differentiableAt.hasFDerivAt).unique
    (tr.congr_of_eventuallyEq eq)
  refine ⟨f,by simp [f],df,tran.eventually inV,?_⟩
  intro w v e
  change w=v
  have ww := congrArg (fun l : Vec d →L[ℂ] Vec d => l w) ident
  have vv := congrArg (fun l : Vec d →L[ℂ] Vec d => l v) ident
  exact ww.symm.trans ((congrArg (fderiv ℂ π (f 0)) e).trans vv)

/-- Translate a normalized family-of-places chart into the single principal
open of genuine immersions requested by GoodRegular in the original ambient
coordinates. The polynomial projection controls the differential rank. -/
theorem analytic_principal_of_places (hc : ClosedG V) [Algebra (BP d) (RegularRing V)]
    (atlas : AnalyticPlaces (RegularRing V) d) : ∃ f, Principal V (AnalyticImmersionAt d V) f := by
  obtain ⟨a,ha,charts⟩ := atlas (var V)
  apply principal_of_ring a ha
  intro p hp ne
  let τ := residueEval p hp
  let u : Vec d := fun i=>τ (algebraMap (BP d) (RegularRing V) (X i))
  obtain ⟨g,an,atp,places⟩ := charts τ ne
  let s (w : Vec d) : Point n := (fun i=>g w (.inl i),fun i=>g w (.inr i))
  have init (i : Coord n) : g u i = coords p i := (atp i).trans (eval_X (f := coords p) i)
  have h0 : s u=p := Prod.ext (funext fun i => init (.inl i)) (funext fun i => init (.inr i))
  have analytic : AnalyticAt ℂ s u := (AnalyticAt.pi fun i=>an (.inl i)).prod (AnalyticAt.pi fun i=>an (.inr i))
  have tor (i : Fin n) : ∀ᶠ w in 𝓝 u,g w (.inr i) ≠ 0 :=
    (an (.inr i)).continuousAt.eventually_ne (show (s u).2 i ≠ 0 from by rw [h0]; exact hc.1 p hp i)
  choose P hP using fun i : Fin d => Ideal.Quotient.mk_surjective (algebraMap (BP d) (RegularRing V) (X i))
  let π (q : Point n) : Vec d := fun i => eval (coords q) (P i)
  have diff : Differentiable ℂ π := differentiable_pi.mpr (fun i=>poly_hol (poly_eval _))
  have actual : ∀ᶠ x in 𝓝 u, s x ∈ V ∧ π (s x)=x := by
    filter_upwards [places,eventually_all.mpr tor] with x place htor
    obtain ⟨ω,over,rest⟩ := place
    have e : placePoint ω=s x := Prod.ext (funext fun i=>rest (.inl i)) (funext fun i=>rest (.inr i))
    have ht : Torus (placePoint ω).2 := by rw [e]; exact htor
    have hv := place_actual hc ω ht
    rw [e] at hv
    refine ⟨hv,?_⟩
    funext i
    change eval (coords (s x)) (P i) = x i
    rw [← e,← place_eval,hP,over,aeval_X]
  have proof := analytic_immersion_of_section s π analytic diff (actual.mono fun x hx=>hx.1) (actual.mono fun x hx=>hx.2)
  rw [h0] at proof
  exact proof

theorem open_analytic_immersion_of_trdeg (hc : ClosedG V) (hi : Irred V) (degree : trdeg ℂ (RegularRing V)=d) :
    ∃ f, Principal V (AnalyticImmersionAt d V) f := by
  have _ : (vanishing V).IsPrime := vanishing_prime hi
  obtain ⟨s,g,inj,int⟩ := exists_integral_inj_algHom_of_fg ℂ (RegularRing V)
  let _ : Algebra (BP s) (RegularRing V) := g.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (BP s) (RegularRing V) := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  let _ : FaithfulSMul (BP s) (RegularRing V) := (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  let _ : Algebra.IsIntegral (BP s) (RegularRing V) := ⟨int⟩
  obtain ⟨b,hb⟩ := exists_isTranscendenceBasis ℂ (BP s)
  have eq := hb.cardinalMk_eq_trdeg.symm.trans (hb.algebraMap_comp (A := RegularRing V)).cardinalMk_eq_trdeg
  obtain rfl : s=d := by simpa [BP,degree] using eq
  exact analytic_principal_of_places hc (fun z => normalized_analytic_places z)

theorem fibre_analytic_immersion_principal (h : FiberModel V R W) : ∃ f, Principal W (AnalyticImmersionAt (n-2) W) f :=
  open_analytic_immersion_of_trdeg h.closed h.irred (dimension_of_coordinates h.closed h.irred
    ((coords_fixed h.fixed).mpr h.codim.1) (fun hi=>h.codim.2 ((coords_fixed h.fixed).mp hi)))

end EAC.ResultI.Normal14
end
