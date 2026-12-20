module
public import SKMidpoint

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
open ProbabilityTheory
variable {β : ℝ} {c : ℝ → ℝ} {ν ρ : Measure ℝ}

def halfStrip (β : ℝ) : Set ℂ := {z | z.re ∈ Ioo (-(β/2)) (β/2)}

theorem tilt_analytic (h : FoldedLaw β c ν) :
    AnalyticOnNhd ℂ (complexMGF id (bothTilt β ν)) (halfStrip β) := by
  apply analyticOnNhd_complexMGF.mono
  exact fun z hz => mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (isOpen_Ioo.mem_nhds (show z.re ∈ Ioo (-(β/2)) (β/2) from hz))
    (fun _ hx => (tilt_mgf h hx).1))

theorem tilt_unique (hb : 0 < β) (h : FoldedLaw β c ν) (g : FoldedLaw β c ρ) :
    bothTilt β ν = bothTilt β ρ := by
  have := both_finite hb h
  have := both_finite hb g
  have k : (0:ℝ) ∈ Ioo (-(β/2)) (β/2) := ⟨neg_neg_of_pos (half_pos hb),half_pos hb⟩
  have l : Set.EqOn (complexMGF id (bothTilt β ν)) (complexMGF id (bothTilt β ρ)) (halfStrip β) := by
    refine (tilt_analytic h).eqOn_of_preconnected_of_frequently_eq (tilt_analytic g)
      ((convex_Ioo (-(β/2)) (β/2)).linear_preimage Complex.reLm).isPreconnected
      (z₀ := (0:ℂ)) k ?_
    have e : ∃ᶠ (x : ℝ) in 𝓝[≠] (0:ℝ),
        complexMGF id (bothTilt β ν) (x:ℂ) = complexMGF id (bothTilt β ρ) (x:ℂ) := by
      apply Eventually.frequently
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds k)] with t ht
      rw [complexMGF_ofReal,complexMGF_ofReal,(tilt_mgf h ht).2,(tilt_mgf g ht).2]
    rw [frequently_iff_seq_forall] at e ⊢
    obtain ⟨xs,hx,he⟩ := e
    refine ⟨fun n => xs n,?_,he⟩
    rw [tendsto_nhdsWithin_iff] at hx ⊢
    exact ⟨by simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hx.1,
      by simpa using hx.2⟩
  apply Measure.ext_of_charFun
  funext y
  rw [← complexMGF_id_mul_I,← complexMGF_id_mul_I]
  apply l
  simpa [halfStrip] using k

theorem tilt_recover (h : FoldedLaw β c ν) :
    (bothTilt β ν).map abs = halfTilt β ν + halfTilt β ν := by
  have a : ∀ᵐ x ∂halfTilt β ν, 0 ≤ x :=
    (withDensity_absolutelyContinuous _ _).ae_le h.support
  rw [bothTilt,Measure.map_add _ _ (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable,Measure.map_map (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable measurable_neg]
  have e : abs =ᵐ[halfTilt β ν] id := a.mono fun _ hx => abs_of_nonneg hx
  have f : abs ∘ Neg.neg =ᵐ[halfTilt β ν] id :=
    a.mono fun x hx => (abs_neg x).trans (abs_of_nonneg hx)
  rw [Measure.map_congr e,Measure.map_congr f,Measure.map_id]

theorem tilt_inverse (β : ℝ) (ν : Measure ℝ) :
    (halfTilt β ν).withDensity (fun x => (midpointW β x)⁻¹) = ν := by
  rw [halfTilt,← withDensity_mul _ (g := fun x => (midpointW β x)⁻¹) (midpoint_meas β) (midpoint_meas β).inv]
  have e : midpointW β * (fun x => (midpointW β x)⁻¹) = 1 := by
    funext x
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  rw [e,withDensity_one]

theorem folding_unique (hb : 0 < β) (h : FoldedLaw β c ν) (g : FoldedLaw β c ρ) :
    ν = ρ := by
  have e := congrArg (Measure.map abs) (tilt_unique hb h g)
  rw [tilt_recover h,tilt_recover g] at e
  have u : halfTilt β ν = halfTilt β ρ := by
    ext s
    have q := congrArg (fun μ : Measure ℝ => μ s) e
    simp only [Measure.add_apply] at q
    exact le_antisymm (le_of_not_gt (fun l => (ENNReal.add_lt_add l l).ne q.symm))
      (le_of_not_gt fun l => (ENNReal.add_lt_add l l).ne q)
  exact (tilt_inverse β ν).symm.trans (by rw [u,tilt_inverse])

-- REPORTS
end SK
end
end
#check SK.tilt_analytic
#print axioms SK.tilt_analytic
#check SK.tilt_unique
#print axioms SK.tilt_unique
#check SK.tilt_recover
#print axioms SK.tilt_recover
#check SK.tilt_inverse
#print axioms SK.tilt_inverse
#check SK.folding_unique
#print axioms SK.folding_unique
