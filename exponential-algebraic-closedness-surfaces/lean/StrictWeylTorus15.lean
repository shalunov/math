module
public import StrictPhaseReach15
public import Mathlib.Analysis.Fourier.AddCircleMulti
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory UnitAddTorus
open scoped ComplexConjugate
namespace EAC.ResultI.Phase15
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {d:ℕ}
abbrev Tor (d:ℕ):=UnitAddTorus (Fin d)

theorem char_zero_mean (n:Fin d→ℤ) (nz:n≠0) : (∫x:Tor d,mFourier n x)=0:=by
  have test:= (orthonormal_iff_ite.mp (orthonormal_mFourier (d:=Fin d))) (0:Fin d→ℤ) n
  simpa only [ContinuousMap.inner_toLp,←mFourier_neg,neg_zero,←mFourier_add,add_zero,zero_add,if_neg nz.symm] using test

theorem mean_one : ∀ᶠ T:ℝ in atTop,dyadicMean (fun _=>(1:ℂ)) T=1:=by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T tp
  simp [dyadicMean,show 2*T-T=T by ring,Complex.real_smul,Complex.ofReal_ne_zero.mpr tp.ne']

/-- Character criterion on the actual finite-dimensional unit torus, for continuous-time
dyadic sampling. It also works for dimension zero. -/
theorem dyadic_weyl (p:ℝ→Tor d) (U:ℝ) (hc:ContinuousOn p (Ioi U))
    (cancel:∀n:Fin d→ℤ,n≠0→Tendsto (dyadicMean (fun t=>mFourier n (p t))) atTop (𝓝 0)) :
    ∀f:C(Tor d,ℂ),Tendsto (dyadicMean (fun t=>f (p t))) atTop (𝓝 (∫x,f x)) := by
  let S:=sample p U hc
  let L:=haarFunctional (volume:Measure (Tor d))
  have evals:=sample_good p U hc
  have law:=dense_tests (Set.range (mFourier (d:=Fin d))) span_mFourier_closure_eq_top S L
    (evals.mono (fun _ h=>h.2)) (haar_bound (μ:=volume))
  have alltest:∀f∈Set.range (mFourier (d:=Fin d)),Tendsto (fun t=>S t f) atTop (𝓝 (L f)):=by
    rintro _ ⟨n,rfl⟩
    have eq : (fun t=>S t (mFourier n))=ᶠ[atTop] dyadicMean (fun t=>mFourier n (p t)):=evals.mono (fun t ht=>ht.1 _)
    by_cases nz:n=0
    · subst n;rw [mFourier_zero] at eq ⊢
      change Tendsto (fun t=>S t 1) atTop (𝓝 (∫ _:Tor d,(1:ℂ)))
      rw [integral_const,probReal_univ,one_smul]
      exact tendsto_const_nhds.congr' (eq.trans mean_one).symm
    · change Tendsto _ _ (𝓝 (∫x:Tor d,mFourier n x))
      rw [char_zero_mean n nz]
      exact (cancel n nz).congr' eq.symm
  intro f
  exact (law alltest f).congr' (evals.mono (fun t ht=>ht.1 f))

theorem weyl_reach (p:ℝ→Tor d) (U:ℝ) (hc:ContinuousOn p (Ioi U))
    (cancel:∀n:Fin d→ℤ,n≠0→Tendsto (dyadicMean (fun t=>mFourier n (p t))) atTop (𝓝 0))
    (target:Tor d) (ε:ℝ) (ep:0<ε):
    ∀ᶠ T:ℝ in atTop,∃R∈Icc T (2*T),dist (p R) target<ε:=
  reach_every_interval (volume:Measure (Tor d)) p (dyadic_weyl p U hc cancel) target ε ep
end EAC.ResultI.Phase15
end
