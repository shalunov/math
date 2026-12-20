module
public import SKPredictiveMoment

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

theorem predictive_law (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (e : Fin m) :
    (m:ℝ≥0∞) • linkedLaw ρ m e m =
    (panelLaw ρ m).prod (overlapMarginal ρ) + ∑ i ∈ Finset.univ.erase e, linkedLaw ρ m e i := by
  have : IsFiniteMeasure ((m:ℝ≥0∞) • linkedLaw ρ m e m) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one];exact ENNReal.natCast_lt_top m⟩
  apply mixed_ext
  intro F h b k
  have w (l : Measure (ReplicaPanel m × ↥Band)) [IsFiniteMeasure l] :
      Integrable (mixedPair F k) l := compact_int _ (by unfold mixedPair;fun_prop)
  change (∫ z, mixedPair F k z ∂_) = ∫ z, mixedPair F k z ∂_
  rw [integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,
    integral_add_measure (w _) (w _),integral_finsetSum_measure (fun i _ => w _)]
  exact predictive_moment hg hb s e h b k

theorem finite_law_sum {P : Type} [MeasurableSpace P] {ι : Type} (u : Finset ι)
    (f : ι → Measure P) [∀ i, IsFiniteMeasure (f i)] (S : Set P) :
    (∑ i ∈ u, f i).real S = ∑ i ∈ u, (f i).real S := by
  induction u using Finset.induction_on with
  | empty => simp [measureReal_def]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,measureReal_add_apply,ih]

theorem event_gg (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (e : Fin m) {A : Set (ReplicaPanel m)} (a : MeasurableSet A)
    {B : Set ↥Band} (b : MeasurableSet B) :
    m * ρ.toMeasure.real {x | firstPanel m x ∈ A ∧ x (e,m) ∈ B} =
      ρ.toMeasure.real (firstPanel m ⁻¹' A) * (overlapMarginal ρ).real B +
      ∑ i ∈ Finset.univ.erase e, ρ.toMeasure.real {x | firstPanel m x ∈ A ∧ x (e,i.val) ∈ B} := by
  have h := congrArg (fun l : Measure (ReplicaPanel m × ↥Band) => l.real (A ×ˢ B))
    (predictive_law hg hb s e)
  have t (i : ℕ) : (linkedLaw ρ m e i).real (A ×ˢ B) =
      ρ.toMeasure.real {x | firstPanel m x ∈ A ∧ x (e,i) ∈ B} := by
    rw [measureReal_def,linkedLaw,Measure.map_apply ((first_panel_cont m).measurable.prodMk
      (show Measurable (fun x : ReplicaTape => x (e.val,i)) from measurable_pi_apply _)) (a.prod b)]
    rfl
  rw [measureReal_add_apply,measureReal_prod_prod,finite_law_sum,
    measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ← measureReal_def,t,panelLaw,measureReal_def,measureReal_def,Measure.map_apply (first_panel_cont m).measurable a] at h
  simp_rw [t] at h
  exact h

-- REPORTS
end SK
end
end
#check SK.predictive_law
#print axioms SK.predictive_law
#check SK.finite_law_sum
#print axioms SK.finite_law_sum
#check SK.event_gg
#print axioms SK.event_gg
