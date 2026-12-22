module
public import StrictNormalFluxEstimate15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module MeasureTheory Metric
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

theorem logProduct_insert (j : Fin (d+1)) (z : ℂ) (y : Vec d) :
    logProduct (j.insertNth z y) = (1+|Real.log ‖z‖|) * logProduct y := by
  rw [logProduct,j.prod_univ_succAbove]; simp [logProduct]

theorem crossingMajorant_eq (y : Vec d) :
    crossingMajorant y = logProduct y / ∏ a, ‖y a‖ := by
  simp [crossingMajorant,simpleLogPole,logProduct,Finset.prod_div_distrib]

/-- Uniform boundary error for the actual normalized logarithmic coordinates,
with weights allowed to vary with the cutoff radius. -/
theorem actual_normal_annulus_error (P : Matrix (Fin (d+1)) (Fin n) ℂ)
    (C : Rows n (d+1)) (u : Fin n → Vec (d+1) → ℂ)
    (an : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0)
    (zero : ∀ᶠ z in 𝓝 (0:Vec (d+1)), ∀ j, z j=0 →
      (∀ k, k ≠ j → z k ≠ 0) → normedVolume P C u z = 0) (j : Fin (d+1)) :
    ∃ U ∈ 𝓝 (0:Vec (d+1)), ∃ K : ℝ, 0 ≤ K ∧ ∀ (e A : ℝ),
      0 < e → 2*e ≤ 1 → 0 ≤ A → ∀ (w : Vec (d+1) → ℂ),
      (∀ t, w t ≠ 0 → t ∈ U ∧ Torus t ∧ ‖w t‖ ≤ A/e) →
      ‖∫ y, (∫ z in cutoffRing e, w (j.insertNth z y) *
          cofactorFlux P (chartMonomial C u) axis j (j.insertNth z y)) ∂(tangentialMeasure d)‖ ≤
        K * A * (e*(1+|Real.log e|)) := by
  obtain ⟨M,mp,hm⟩ := cofactorFlux_corner_bound P C u an nz zero j
  let U := {z : Vec (d+1) | Torus z → (∏ a, ‖z (j.succAbove a)‖) *
    ‖cofactorFlux P (chartMonomial C u) axis j z‖ ≤ M * logProduct z}
  let K := (4 * volume.real (closedBall (0:ℂ) 1) * M) * ∫ y, crossingMajorant y ∂(tangentialMeasure d)
  have nmaj (y : Vec d) : 0 ≤ crossingMajorant y :=
    Finset.prod_nonneg (fun _ _ => simpleLogPole_nonneg _)
  refine ⟨U,hm,K,by dsimp [K]; exact mul_nonneg (by positivity) (integral_nonneg nmaj),?_⟩
  intro e A ep es ap w hw
  have b (y : Vec d) (z : ℂ) (_ : z ∈ cutoffRing e) :
      ‖w (j.insertNth z y) * cofactorFlux P (chartMonomial C u) axis j (j.insertNth z y)‖ ≤
        (M*A*crossingMajorant y) * (1+|Real.log ‖z‖|)/e := by
    let t : Vec (d+1) := j.insertNth z y
    by_cases qw : w t = 0
    · rw [show w (j.insertNth z y) = 0 from qw,zero_mul,norm_zero]
      have c := nmaj y; positivity
    obtain ⟨loc,tor,ww⟩ := hw t qw
    have c := loc tor
    have yy (a : Fin d) : y a ≠ 0 := by simpa [t] using (tor (j.succAbove a))
    have pp : 0 < ∏ a, ‖y a‖ := Finset.prod_pos (fun i _ => norm_pos_iff.mpr (yy i))
    change (∏ a, ‖(j.insertNth (α:=fun _ => ℂ) z y) (j.succAbove a)‖) * _ ≤ _ at c
    simp only [Fin.insertNth_apply_succAbove] at c
    rw [show t = j.insertNth z y from rfl,logProduct_insert] at c
    have c' : ‖cofactorFlux P (chartMonomial C u) axis j t‖ ≤
        (M * ((1+|Real.log ‖z‖|)*logProduct y))/(∏ a, ‖y a‖) := by
      apply (le_div_iff₀ pp).mpr
      simpa [t,mul_comm] using c
    exact (norm_mul ..).le.trans ((mul_le_mul ww c' (norm_nonneg _) (by positivity)).trans_eq (by
      rw [crossingMajorant_eq]; ring))
  have e0 := integrate_crossing_cutoff e (M*A) ep es (mul_nonneg mp ap)
    (fun y z => w (j.insertNth z y) * cofactorFlux P (chartMonomial C u) axis j (j.insertNth z y)) b
  exact e0.trans_eq (by dsimp [K]; ring)

end EAC.ResultI.StrictCone
end
