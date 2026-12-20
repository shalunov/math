module
public import SKPowerCurvature

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {T : (Fin m → History n) → ℝ}

def powerGap (β : ℝ) (k : ℕ) (ν : Measure (History n)) :=
  ∫ p, staticCoord β (p,p)^k - ∫ q, staticCoord β (p,q)^k ∂ν ∂ν

theorem iid_one {P : Type} [MeasurableSpace P] {ρ : Measure P} [IsProbabilityMeasure ρ]
    {f : P → ℝ} (h : Tame f) :
    (∫ x, f (x 0) ∂iidPaths ρ 1) = ∫ p, f p ∂ρ := by
  have a : MeasurePreserving (fun x : Fin 1 → P => x 0) (iidPaths ρ 1) ρ :=
    measurePreserving_eval _ _
  have j := (tame_int (μ:=ρ) h).1
  rw [← a.map_eq] at j
  exact (integral_map a.measurable.aemeasurable j).symm.trans (by rw [a.map_eq])

theorem one_score (β : ℝ) (k : ℕ) (z : PowerDraw n) :
    cavityScore β k (0 : Fin 1) (fun _ => 1) (z k) μ = ∫ p, tensorSource β (z k) p ∂μ := by
  simp only [cavityScore,one_mul]
  exact iid_one (source_tame β (z k))

theorem one_pairing (β : ℝ) (k : ℕ) :
    cavityPairing β k (0 : Fin 1) (fun _ => 1) μ = powerGap β k μ := by
  simp only [cavityPairing,Fin.sum_univ_one,Nat.cast_one,one_mul]
  exact iid_one (tame_sub (pair_tame (static_pow_tame β n k) (measurable_id.prodMk measurable_id))
    (tame_avg (static_pow_tame β n k) μ))

theorem power_gap_cap (β : ℝ) (k : ℕ) : |powerGap β k μ| ≤ 2 := by
  have u (x y : History n) : ‖staticCoord β (x,y)^k‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (static_abs ..)
  rw [powerGap,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=2) ?_).trans_eq (by simp)
  filter_upwards with x
  have t := norm_integral_le_of_norm_le_const (μ:=μ) (C:=1) (Eventually.of_forall (u x))
  exact (norm_sub_le ..).trans ((add_le_add (u x x) t).trans_eq (by simp;norm_num))

-- REPORTS
end SK
end
end
#check SK.iid_one
#print axioms SK.iid_one
#check SK.one_score
#print axioms SK.one_score
#check SK.one_pairing
#print axioms SK.one_pairing
#check SK.power_gap_cap
#print axioms SK.power_gap_cap
