module
public import StrictWindowRegular14
public import StrictNormalizedCharts15
@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Normal14
variable {n d : ℕ} {V : Set (Point n)}

def AnalyticPlaces (S : Type) [CommRing S] [Algebra ℂ S] (d : ℕ) [Algebra (BP d) S] :=
  ∀ {ι : Type} [Fintype ι] (z : ι → S), ∃ a : S, a≠0 ∧
  ∀ τ : S →ₐ[ℂ] ℂ, τ a ≠ 0 →
    let u : Vec d := fun i=>τ (algebraMap (BP d) S (X i))
    ∃ g : Vec d → ι → ℂ, (∀ i,AnalyticAt ℂ (fun x=>g x i) u) ∧ (∀ i,g u i=τ (z i)) ∧
    ∀ᶠ x in 𝓝 u, ∃ ω : S →ₐ[ℂ] ℂ, overPlace (aeval x) ω ∧ ∀ i,ω (z i)=g x i

def ImmersionAt (d : ℕ) (V : Set (Point n)) (p : Point n) :=
  ∃ φ : Vec d → Point n, φ 0=p ∧ (∀ᶠ w in 𝓝 0, φ w∈V ∧ DifferentiableAt ℂ φ w) ∧
    Function.Injective (fderiv ℂ φ 0)

/-- Translate an analytic section to an immersion based at zero. An actual
local left inverse forces injectivity of its complex Fréchet derivative. -/
theorem immersion_of_section (hc : Vec d → Point n) (π : Point n → Vec d)
    {u : Vec d} (analytic : AnalyticAt ℂ hc u) (diff : Differentiable ℂ π)
    (inV : ∀ᶠ v in 𝓝 u,hc v ∈ V) (inv : ∀ᶠ v in 𝓝 u,π (hc v)=v) : ImmersionAt d V (hc u) := by
  let f (w : Vec d) := hc (w+u)
  have tr : HasFDerivAt (fun w : Vec d=>w+u) (ContinuousLinearMap.id ℂ _) 0 := (hasFDerivAt_id _).add_const _
  have tran : Tendsto (fun w : Vec d=>w+u) (𝓝 0) (𝓝 u) := by simpa using tr.continuousAt.tendsto
  have df : AnalyticAt ℂ f 0 := by
    exact analytic.comp_of_eq (f := fun w : Vec d=>w+u) (analyticAt_id.add analyticAt_const) (zero_add _)
  have eq : π ∘ f =ᶠ[𝓝 (0:Vec d)] (fun w=>w+u) := tran.eventually inv
  have ident := ((diff (f 0)).hasFDerivAt.comp 0 df.differentiableAt.hasFDerivAt).unique
    (tr.congr_of_eventuallyEq eq)
  refine ⟨f,by simp [f],(tran.eventually inV).and (df.eventually_analyticAt.mono fun w hw=>hw.differentiableAt),?_⟩
  intro w v e
  change w=v
  have ww := congrArg (fun l : Vec d →L[ℂ] Vec d => l w) ident
  have vv := congrArg (fun l : Vec d →L[ℂ] Vec d => l v) ident
  exact ww.symm.trans ((congrArg (fderiv ℂ π (f 0)) e).trans vv)

/-- Translate a normalized family-of-places chart into the single principal
open of genuine immersions requested by GoodRegular in the original ambient
coordinates. The polynomial projection controls the differential rank. -/
theorem principal_of_places (hc : ClosedG V) [Algebra (BP d) (RegularRing V)]
    (atlas : AnalyticPlaces (RegularRing V) d) : ∃ f, Principal V (ImmersionAt d V) f := by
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
  have proof := immersion_of_section s π analytic diff (actual.mono fun x hx=>hx.1) (actual.mono fun x hx=>hx.2)
  rw [h0] at proof
  exact proof

/-- It suffices to furnish normalized analytic places for integral domain
algebras; the normalization, equality of dimensions, chart at every point on
one principal open, and frequency through all window centers are handled here. -/
theorem regular_principal_of_normalization (hc : ClosedG V) (hi : Irred V) (fold : Fold V)
    (banks : ∀ {d : ℕ} [Algebra (BP d) (RegularRing V)]
      [IsScalarTower ℂ (BP d) (RegularRing V)] [FaithfulSMul (BP d) (RegularRing V)]
      [Algebra.IsIntegral (BP d) (RegularRing V)], AnalyticPlaces (RegularRing V) d) :
    ∃ f, Principal V (RegularAt V) f := by
  have _ : (vanishing V).IsPrime := vanishing_prime hi
  obtain ⟨d,g,inj,int⟩ := exists_integral_inj_algHom_of_fg ℂ (RegularRing V)
  obtain rfl : d=n := normalization_dim hc hi fold g inj int
  let _ : Algebra (BP d) (RegularRing V) := g.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (BP d) (RegularRing V) := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  let _ : FaithfulSMul (BP d) (RegularRing V) := (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  let _ : Algebra.IsIntegral (BP d) (RegularRing V) := ⟨int⟩
  exact principal_of_places hc banks

theorem regular_open (hc : ClosedG V) (hi : Irred V) (fold : Fold V) : ∃ f, Principal V (RegularAt V) f := by
  have _ : (vanishing V).IsPrime := vanishing_prime hi
  apply regular_principal_of_normalization hc hi fold
  intro d _ _ _ _ ι _ z
  exact normalized_analytic_places z

theorem strictGeometry_iff_windows : Count.HP.Path.StrictGeometry ↔ BareWindows :=
  geometry_iff_bare (fun hv=>regular_open hv.1.1 hv.1.2.1 hv.2.1)

end EAC.ResultI.Normal14
end
