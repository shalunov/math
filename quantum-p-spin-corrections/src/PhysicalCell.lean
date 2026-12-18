module

public import PhysicalTime
public import Mathlib.MeasureTheory.Measure.Haar.Unique
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def cutIntervals (L R : ℝ) : ι ⊕ κ → Set ℝ :=
  Sum.elim (fun _ => Set.Icc 0 L) (fun _ => Set.Icc L (L+R))

/-- The box identifying one exact assignment of the clock labels to two segments. -/
def cutRect (L R : ℝ) : Measure ((ι ⊕ κ) → ℝ) :=
  Measure.pi fun j => volume.restrict (cutIntervals L R j)

def splitShift (L : ℝ) (j : ι ⊕ κ) (s : ℝ) : ℝ :=
  Sum.elim (fun _ => s) (fun _ => L+s) j

theorem translate_window (L R : ℝ) :
    MeasurePreserving (fun s : ℝ => L+s) (volume.restrict (Set.Icc 0 R))
      (volume.restrict (Set.Icc L (L+R))) := by
  have hv := measurePreserving_add_left (volume : Measure ℝ) L
  refine ⟨hv.measurable,?_⟩
  have he : (fun s : ℝ => L+s) ⁻¹' Set.Icc L (L+R) = Set.Icc 0 R := by
    ext s
    simp only [Set.mem_preimage,Set.mem_Icc]
    constructor <;> intro h <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [← he,← Measure.restrict_map hv.measurable measurableSet_Icc,hv.map_eq]

theorem shift_rect_law (L R : ℝ) :
    MeasurePreserving (fun z : (ι → ℝ) × (κ → ℝ) => clockJoin L z.1 z.2)
      ((Latest.rect ι L).prod (Latest.rect κ R)) (cutRect (ι:=ι) (κ:=κ) L R) := by
  let w : ι ⊕ κ → Measure ℝ := Sum.elim (fun _ => Latest.timeLaw L) (fun _ => Latest.timeLaw R)
  let ρ : ι ⊕ κ → Measure ℝ := fun j => volume.restrict (cutIntervals L R j)
  haveI (j : ι ⊕ κ) : IsFiniteMeasure (w j) := by cases j <;> dsimp [w,Latest.timeLaw] <;> infer_instance
  haveI (j : ι ⊕ κ) : IsFiniteMeasure (ρ j) := by cases j <;> dsimp [ρ,cutIntervals] <;> infer_instance
  have hp (j : ι ⊕ κ) : MeasurePreserving (splitShift L j) (w j) (ρ j) := by
    cases j
    · exact MeasurePreserving.id _
    · exact translate_window L R
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)).symm
  have h₁ : MeasurePreserving e ((Latest.rect ι L).prod (Latest.rect κ R)) (Measure.pi w) :=
    measurePreserving_sumPiEquivProdPi_symm w
  convert (measurePreserving_pi w ρ hp).comp h₁ using 1
  · funext z j; cases j <;> rfl
  · rfl

theorem cell_of_long_box (L R : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    cutRect (ι:=ι) (κ:=κ) L R = (Latest.rect (ι ⊕ κ) (L+R)).restrict
      (Set.univ.pi (cutIntervals L R)) := by
  unfold cutRect Latest.rect Latest.timeLaw
  rw [Measure.restrict_pi_pi]
  congr 1
  funext j
  rw [Measure.restrict_restrict (by cases j <;> exact measurableSet_Icc)]
  congr 1
  symm
  apply Set.inter_eq_left.mpr
  cases j <;> intro t ht
  · exact ⟨ht.1,by linarith [ht.2]⟩
  · exact ⟨by linarith [ht.1],ht.2⟩

theorem rect_support (L : ℝ) : ∀ᵐ u ∂(Latest.rect ι L), ∀ j, u j ∈ Set.Icc 0 L := by
  apply ae_all_iff.mpr
  intro j
  exact (Measure.quasiMeasurePreserving_eval (fun _ : ι => Latest.timeLaw L) j).ae
    (ae_restrict_mem measurableSet_Icc)

def openWeight (V : Spin n → ℝ) (Γ L : ℝ) (c : ι → Fin n) (x y : Spin n) (A : Set (ι → ℝ)) : ℝ :=
  Γ^(Fintype.card ι) * (if finalSpin c x = y then ∫ u in A, Real.exp (work V c x L u) ∂Latest.rect ι L else 0)

/-- Exact fixed cell, with arbitrary measurable local chronological block tests. -/
theorem masked_cut_integral (V : Spin n → ℝ) (Γ : ℝ) (c : ι → Fin n) (d : κ → Fin n)
    (x : Spin n) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (A : Set (ι → ℝ)) (B : Set (κ → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ z, A.indicator (fun _ => (1:ℝ)) z.1 * B.indicator (fun _ => (1:ℝ)) z.2 *
       Real.exp (work V (Sum.elim c d) x (L+R) (clockJoin L z.1 z.2))
         ∂(Latest.rect ι L).prod (Latest.rect κ R)) =
    (∫ u in A, Real.exp (work V c x L u) ∂Latest.rect ι L) *
     (∫ v in B, Real.exp (work V d (finalSpin c x) R v) ∂Latest.rect κ R) := by
  haveI : IsFiniteMeasure (Latest.rect ι L) := by unfold Latest.rect Latest.timeLaw; infer_instance
  haveI : IsFiniteMeasure (Latest.rect κ R) := by unfold Latest.rect Latest.timeLaw; infer_instance
  calc
    _ = ∫ z, A.indicator (fun u => Real.exp (work V c x L u)) z.1 *
        B.indicator (fun v => Real.exp (work V d (finalSpin c x) R v)) z.2
        ∂(Latest.rect ι L).prod (Latest.rect κ R) := by
      apply integral_congr_ae
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=Latest.rect ι L) (ν:=Latest.rect κ R)).ae (rect_support (ι:=ι) L),
        (Measure.quasiMeasurePreserving_snd (μ:=Latest.rect ι L) (ν:=Latest.rect κ R)).ae (rect_support (ι:=κ) R)] with z hu hv
      rw [joined_boltzmann_weight V c d x hL hR _ _ (fun j => (hu j).2) (fun j => (hv j).1)]
      by_cases ha : z.1 ∈ A <;> by_cases hb : z.2 ∈ B <;> simp [ha,hb]
    _ = _ := by rw [integral_prod_mul,integral_indicator hA,integral_indicator hB]

/-- Exact matrix endpoint contraction at fixed label sets, not after a positivity assumption. -/
theorem openWeight_join (V : Spin n → ℝ) (Γ L R : ℝ) (c : ι → Fin n) (d : κ → Fin n)
    (x z : Spin n) (A : Set (ι → ℝ)) (B : Spin n → Set (κ → ℝ)) :
    (∑ y : Spin n, openWeight V Γ L c x y A * openWeight V Γ R d y z (B y)) =
      if finalSpin (Sum.elim c d) x = z then
        Γ^(Fintype.card ι + Fintype.card κ) *
        (∫ u in A, Real.exp (work V c x L u) ∂Latest.rect ι L) *
        (∫ v in B (finalSpin c x), Real.exp (work V d (finalSpin c x) R v) ∂Latest.rect κ R)
      else 0 := by
  classical
  rw [sum_eq_single (finalSpin c x),final_join]
  · by_cases hz : finalSpin d (finalSpin c x) = z <;> simp [openWeight,hz,pow_add] <;> ring
  · intro y hy hne
    simp [openWeight,Ne.symm hne]
  · simp

#print axioms shift_rect_law
#print axioms cell_of_long_box
#print axioms masked_cut_integral
#print axioms openWeight_join
end Paper3.PhysicalGlue

