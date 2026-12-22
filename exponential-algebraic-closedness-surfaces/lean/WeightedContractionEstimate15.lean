module
public import WeightedStripCauchy15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15

theorem detDensity_ae {e:ℕ} {s Ω:Set (Vec e)} (os:IsOpen Ω) (ms:MeasurableSet s) (sub:s⊆Ω)
    {f:Vec e→Vec e} (sm:ContDiffOn ℂ 1 f Ω):AEMeasurable (detDensity f) (volume.restrict s):=by
  have h:=sm.continuousOn_fderiv_of_isOpen os le_rfl
  exact ((ENNReal.continuous_ofReal.comp_continuousOn (ContinuousLinearMap.continuous_det.comp_continuousOn h).norm).mono sub).aemeasurable ms

/-- The contraction against the actual polynomial chart rows loses only half a
power of the smoothing scale, uniformly across all chart pieces and radii. -/
theorem polynomial_contraction {n e:ℕ} (S:Set (Vec n)) (pr:ClosedPrime S) (dim:¬AtLeast S id (e+1))
    (p q:Fin e→MvPolynomial (Fin n) ℂ):
    ∃D D':ℕ,∀(Ω s:ℕ→Set (Vec e)) (χ:ℕ→Vec e→Vec n),
      (∀i,IsOpen (Ω i))→(∀i,MeasurableSet (s i))→(∀i,s i⊆Ω i)→
      (∀i,ContDiffOn ℂ 1 (χ i) (Ω i))→(∀i,InjOn (χ i) (s i))→(∀i,MapsTo (χ i) (s i) S)→
      Pairwise (Disjoint on (fun i=>χ i '' s i))→
      ∀(d:ℕ) (K L:Finset (Fin e)) (R C ε:ℝ),0≤C→0<ε→K.card=d+1→L.card=d→
      let F:=fun i v j=>eval (χ i v) (p j)
      let G:=fun i v j=>eval (χ i v) (q j)
      (∀i,MapsTo (F i) (s i) (stripBox K R C ε))→
      (∀i,MapsTo (G i) (s i) (stripBox L R C ε))→
      (ENNReal.ofReal ε)^((-(d+1):ℝ))*(∑'i,∫⁻v in s i,detDensity (F i) v*detDensity (G i) v)≤
      ((D*stripBoxConst K R C)*(D'*stripBoxConst L R C))^(1/2:ℝ)*(ENNReal.ofReal ε)^(-(1/2):ℝ):=by
  obtain ⟨D,hD⟩:=holomorphic_strip_atlas S pr dim p
  obtain ⟨D',hD'⟩:=holomorphic_strip_atlas S pr dim q
  refine ⟨D,D',?_⟩
  intro Ω s χ os ms sub sm inj hit sep d K L R C ε cp ep k l F G fb gb
  have hp:=hD Ω s χ os ms sub sm inj hit sep K R C ε cp fb
  have hq:=hD' Ω s χ os ms sub sm inj hit sep L R C ε cp gb
  rw [k] at hp;rw [l] at hq
  exact strip_geometric_mean (fun i=>volume.restrict (s i)) (fun i=>detDensity (F i)) (fun i=>detDensity (G i))
    (fun i=>detDensity_ae (os i) (ms i) (sub i) (contDiffOn_pi.mpr fun j=>holomorphic_projection_smooth (sm i) (p j)))
    (fun i=>detDensity_ae (os i) (ms i) (sub i) (contDiffOn_pi.mpr fun j=>holomorphic_projection_smooth (sm i) (q j)))
    d (ENNReal.ofReal_ne_zero_iff.mpr ep) ENNReal.ofReal_ne_top hp hq
end EAC.ResultI.Weighted15
end
