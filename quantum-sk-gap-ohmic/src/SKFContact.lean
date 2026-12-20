module
public import SKFIdentification

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


open ScalarCascade
variable [IsProbabilityMeasure α] {hg : 0 ≤ Γ} {η : ℝ → ProbabilityMeasure ℝ}

theorem forward_transport (a : actualForward hg hb X α η) :
    TransportVariation Γ β X α (momentAt (backwardHeat Γ β X α) η) := by
  apply transport_from_carried hg hb X tendsto_id
  apply clock_ae
  intro t ht
  have h : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  exact (moving_tests a h (tracks_floor (r:=fun _ => t) (fun _ => h) tendsto_const_nhds)
    (tracks_right ht)).1.congr' (Eventually.of_forall fun k =>
      (mesh_slopeObservation hg hb X (inner_index k ht)).symm)

theorem forward_minimizer (a : actualForward hg hb X α η)
    (p : AdmissibleTop hb D α z)
    (l : continuumPrice Γ β X α ≤ physicalF Γ β X) :
    ∀ t ∈ lawSupport α,
      IsMinOn (scalarPotential (momentAt (backwardHeat Γ β X α) η)) (Set.Icc (0:ℝ) 1) t := by
  have hS := (identified_continuity a).1
  apply support_contact hS p
  intro t ht
  let u : ↥Band := ⟨t,by linarith [ht.1],ht.2⟩
  obtain ⟨P,hP,hD⟩ := price_transport p hS (forward_transport a) u ht.1
  have j : IsMinOn P (Set.Icc (0:ℝ) 1) 0 := by
    have c := hP 0 (by simp)
    rw [move_start] at c
    have i : ∀ᵐ y ∂α, 0 ≤ y.val := by
      filter_upwards [Measure.support_mem_ae] with y h
      exact (p.2.1 y h).1
    intro e he
    exact (tendsto_nhds_unique c (continuum_price hg hb X i)).le.trans (l.trans
      (ge_of_tendsto (hP e he) (Eventually.of_forall
        fun k => upper_of_trials hg hb (actual_point_trial hg hb X u he k))))
  have v : (1:ℝ)-0 ∈ posTangentConeAt (Set.Icc (0:ℝ) 1) 0 :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc zero_le_one])
  have r := j.localize.hasFDerivWithinAt_nonneg hD.hasFDerivWithinAt v
  let S := momentAt (backwardHeat Γ β X α) η
  change 0 ≤ ((1:ℝ)-0) * (β^2/2 * (scalarPotential S u.val -
    ∫ y, scalarPotential S y.val ∂α)) at r
  simp only [sub_zero,one_mul] at r
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right r (by positivity))

theorem forward_stability (a : actualForward hg hb X α η)
    (p : AdmissibleTop hb D α z)
    (l : continuumPrice Γ β X α ≤ physicalF Γ β X) :
    β^2 * (∫ x, (deriv (printedTerminalMean Γ β X z.val) x)^2 ∂(η z.val).toMeasure) ≤ 1 := by
  have H := actual_heat_flow a p
  have c := forward_minimizer a p l
  have k := support_top p
  have b := support_unit p k
  obtain ⟨v,y⟩ := moment_contact hg hb p H c _ k
  have m := (moment_clock H b).mono (show Set.Ioo z.val 1 ⊆ Set.Icc (0:ℝ) 1 from
    fun _ h => ⟨b.1.trans h.1.le,h.2.le⟩)
  rw [clockRate,H.tail _ ⟨le_rfl,z.property.2⟩,printed_response_eq hg hb] at m
  exact contact_right_slope H.regular b.1 v y (c _ k) (HasDerivWithinAt.Ioi_of_Ioo v m)

-- REPORTS
end SK
end
end
#check SK.forward_transport
#print axioms SK.forward_transport
#check SK.forward_minimizer
#print axioms SK.forward_minimizer
#check SK.forward_stability
#print axioms SK.forward_stability
