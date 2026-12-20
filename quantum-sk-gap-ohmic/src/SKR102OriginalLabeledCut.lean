module

public import SKR102OriginalLabeledMeasure

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Micro Finset
open scoped ENNReal BigOperators
namespace SK
open PhysicalRenewal.Mehl

def r102TwoSlabAbsoluteMeasure (p q : ℕ) (β τ : ℝ) :
    Measure ((Fin p→ℝ)×(Fin q→ℝ)) :=
  ((volume : Measure (Fin p→ℝ)).restrict (strictAbsoluteCalendar p τ)).prod
    ((volume : Measure (Fin q→ℝ)).restrict (strictAbsoluteCalendar q (β-τ)))

private theorem r102_clockTest_without_poisson (Γ β : ℝ)
    (F : ∀ k,(Fin k→ℝ)→ℝ≥0∞) :
    (∑' k,ENNReal.ofReal (Γ^k)*∫⁻ a in strictAbsoluteCalendar k β,F k a) =
      ENNReal.ofReal (Real.exp (Γ*β))*normalizedPhysicalClockTest Γ β F := by
  unfold normalizedPhysicalClockTest
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [←mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 2
  rw [←mul_assoc,←Real.exp_add]
  simp

private theorem r102_two_clock_weight_without_poisson (Γ β τ : ℝ) (hΓ : 0≤Γ) (p q : ℕ) :
    ENNReal.ofReal (Real.exp (Γ*β)) *
      (ENNReal.ofReal (Real.exp (-Γ*τ)*Γ^p)*ENNReal.ofReal (Real.exp (-Γ*(β-τ))*Γ^q)) =
      ENNReal.ofReal (Γ^p)*ENNReal.ofReal (Γ^q) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΓ _)),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (pow_nonneg hΓ _)]
  congr 1
  have hp : Real.exp (Γ*β)*Real.exp (-Γ*τ)*Real.exp (-Γ*(β-τ))=1 := by
    rw [←Real.exp_add,←Real.exp_add,show Γ*β+-Γ*τ+-Γ*(β-τ)=0 by ring,Real.exp_zero]
  calc
    _ = (Real.exp (Γ*β)*Real.exp (-Γ*τ)*Real.exp (-Γ*(β-τ)))*(Γ^p*Γ^q) := by ring
    _ = _ := by rw [hp,one_mul]

private theorem r102_total_calendar_cut (Γ β τ : ℝ) (hΓ : 0≤Γ)
    (hτ : 0≤τ) (hτβ : τ≤β) (F : ∀ k,(Fin k→ℝ)→ℝ≥0∞)
    (me : ∀ k,Measurable (F k)) :
    (∑' k,ENNReal.ofReal (Γ^k)*∫⁻ a in strictAbsoluteCalendar k β,F k a) =
      ∑' w : ℕ×ℕ,(ENNReal.ofReal (Γ^w.1)*ENNReal.ofReal (Γ^w.2))*
        (∫⁻ d,F (w.1+w.2) (joinedPhysicalCutClock w.1 w.2 τ d)
          ∂r102TwoSlabAbsoluteMeasure w.1 w.2 β τ) := by
  rw [r102_clockTest_without_poisson Γ β F,
    normalized_physical_clock_cut Γ β τ hΓ hτ hτβ F me,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro w
  rw [←mul_assoc,r102_two_clock_weight_without_poisson Γ β τ hΓ]
  rfl

def r102TwoSlabJoinedRecord {n p q : ℕ} (τ : ℝ) (x : Cube n)
    (l : Fin p→Fin n) (r : Fin q→Fin n) (d : (Fin p→ℝ)×(Fin q→ℝ)) : History n :=
  record x (p+q) (r102LabeledTape (p+q) (Fin.append l r) (joinedPhysicalCutClock p q τ d))

theorem r102_twoSlab_joined_record_meas {n p q : ℕ} {β τ : ℝ} (hτ : 0≤τ) (hτβ : τ≤β)
    (x : Cube n) (l : Fin p→Fin n) (r : Fin q→Fin n) :
    Measurable (r102TwoSlabJoinedRecord τ x l r) :=
  (measurable_record x (p+q)).comp ((r102_labeled_tape_meas _ _).comp
    (joinedPhysicalCutClock_preserves_restricted p q hτ hτβ).measurable)

/-- One exact common normalized original freeLoops expectation after
two deterministic physical slabs. The shared boundary state is the
actual state obtained by following the first slab; the terminal
closure compares each site's two label parities. The coefficient
has only one original free partition function. -/
theorem r102_original_freeLoops_twoSlab_lintegral {n : ℕ}
    (Γ β τ : ℝ) (hΓ : 0≤Γ) (hτ : 0≤τ) (hτβ : τ≤β)
    (F : History n→ℝ≥0∞) (me : Measurable F) :
    ∫⁻ a,F a ∂freeLoops n Γ β =
      ENNReal.ofReal ((partition (basis (0 : Cube n→ℝ) Γ) β)⁻¹) *
      ∑' x : Cube n,∑' w : ℕ×ℕ,(ENNReal.ofReal (Γ^w.1)*ENNReal.ofReal (Γ^w.2)) *
        ∑ l : Fin w.1→Fin n,∑ r : Fin w.2→Fin n,
          ∫⁻ d, (if (∀ j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j)) then
            F (r102TwoSlabJoinedRecord τ x l r d) else 0)
            ∂r102TwoSlabAbsoluteMeasure w.1 w.2 β τ := by
  rw [r102_original_freeLoops_lintegral_labels Γ β F me]
  congr 1
  apply tsum_congr
  intro x
  let G (k : ℕ) (l : Fin k→Fin n) (a : Fin k→ℝ) :=
    if (∀ j,Even (r102LabelHits l j)) then F (record x k (r102LabeledTape k l a)) else 0
  let H (k : ℕ) (a : Fin k→ℝ) := ∑ l,G k l a
  have mG (k l) : Measurable (G k l) := by
    unfold G
    split
    · exact (me.comp (measurable_record x k)).comp (r102_labeled_tape_meas k l)
    · exact measurable_const
  have mH (k) : Measurable (H k) := Finset.measurable_sum _ (fun l _=>mG k l)
  have eq (k : ℕ) :
      (∑ l,∫⁻ a in strictAbsoluteCalendar k β,G k l a) =
        ∫⁻ a in strictAbsoluteCalendar k β,H k a := by
    exact (lintegral_finsetSum _ (fun l _=>mG k l)).symm
  simp_rw [← show ∀ k l a, G k l a =
    (if (∀ j,Even (r102LabelHits l j)) then F (record x k (r102LabeledTape k l a)) else 0) from
      fun _ _ _=>rfl,eq]
  rw [r102_total_calendar_cut Γ β τ hΓ hτ hτβ H mH]
  apply tsum_congr
  intro w
  congr 1
  let J (l : Fin (w.1+w.2)→Fin n) :=
    ∫⁻ d,G (w.1+w.2) l (joinedPhysicalCutClock w.1 w.2 τ d)
      ∂r102TwoSlabAbsoluteMeasure w.1 w.2 β τ
  change (∫⁻ d,∑ l,G (w.1+w.2) l (joinedPhysicalCutClock w.1 w.2 τ d)
      ∂r102TwoSlabAbsoluteMeasure w.1 w.2 β τ)=_
  have hmm (l : Fin (w.1+w.2)→Fin n) :
      Measurable (fun d : (Fin w.1→ℝ)×(Fin w.2→ℝ)=>
        G (w.1+w.2) l (joinedPhysicalCutClock w.1 w.2 τ d)) :=
    (mG _ l).comp (joinedPhysicalCutClock_preserves_restricted w.1 w.2 hτ hτβ).measurable
  have he : (∫⁻ d,∑ l,G (w.1+w.2) l (joinedPhysicalCutClock w.1 w.2 τ d)
      ∂r102TwoSlabAbsoluteMeasure w.1 w.2 β τ)=∑ l,J l :=
    lintegral_finsetSum _ (fun l _=>hmm l)
  rw [he]
  rw [← (Fin.appendEquiv w.1 w.2).sum_comp J,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro r _
  apply lintegral_congr
  intro d
  change G (w.1+w.2) (Fin.append l r) (joinedPhysicalCutClock w.1 w.2 τ d)=_
  simp only [G,r102_labelHits_append,Nat.even_add,r102TwoSlabJoinedRecord]

end SK

#print axioms SK.r102_twoSlab_joined_record_meas
#print axioms SK.r102_original_freeLoops_twoSlab_lintegral

