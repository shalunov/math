module

public import PhysicalCell
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Renaming integration clocks never changes the spin path or a physical path mask. -/
theorem atTime_relabel (e : ι ≃ κ) (c : κ → Fin n) (x : Spin n) (u : κ → ℝ) (t : ℝ) :
    atTime (c ∘ e) x (u ∘ e) t = atTime c x u t := by
  unfold atTime
  congr 1
  funext i
  exact e.sum_comp (fun j => if c j=i ∧ u j≤t then (1:ℕ) else 0)

theorem work_relabel (e : ι ≃ κ) (V : Spin n → ℝ) (c : κ → Fin n) (x : Spin n)
    (u : κ → ℝ) (L : ℝ) : work V (c ∘ e) x L (u ∘ e) = work V c x L u := by
  unfold work
  simp_rw [atTime_relabel]

theorem final_relabel (e : ι ≃ κ) (c : κ → Fin n) (x : Spin n) :
    finalSpin (c ∘ e) x = finalSpin c x := by
  unfold finalSpin
  congr 1
  funext i
  exact e.sum_comp (fun j => if c j=i then (1:ℕ) else 0)

theorem rectangular_relabel (e : ι ≃ κ) (μ : κ → Measure ℝ) [∀ j, SigmaFinite (μ j)] :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e)
      (Measure.pi fun i => μ (e i)) (Measure.pi μ) :=
  measurePreserving_piCongrLeft μ e

theorem actual_pack_state {x : Spin n} {q : Profile n} (u : Slots q → ℝ) (t : ℝ) :
    state (pack x q (nest q u)) t = atTime (fun j : Slots q => j.1) x u t :=
  (times_agree q x u t).symm

#print axioms atTime_relabel
#print axioms rectangular_relabel
#print axioms actual_pack_state
end Paper3.PhysicalGlue

