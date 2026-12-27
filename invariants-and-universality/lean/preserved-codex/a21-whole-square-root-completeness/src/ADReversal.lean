import ADOrigin

/-! Intertwining modulo null sets gives exact two-sided coordinates on
a single conull set, including for a measurable version of the map. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift

variable {A : Type}

theorem step_val (x : Tape A) (n : ℕ) (j : ℤ) : step^[n] x j = x (j+n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',step,ih]
    congr 1
    omega

theorem back_val (x : Tape A) (n : ℕ) (j : ℤ) : back^[n] x j = x (j-n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',back,ih]
    congr 1
    omega

variable [MeasurableSpace A] {μ : Measure (Tape A)} {R : Tape A → Tape A}

theorem reverse_back (hs : MeasurePreserving step μ μ)
    (he : ∀ᵐ x ∂μ, R (step x) = back (R x)) :
    ∀ᵐ x ∂μ, R (back x) = step (R x) := by
  filter_upwards [(back_preserves hs).quasiMeasurePreserving.ae he] with x hx
  simpa only [step_back] using congrArg step hx.symm

theorem ae_orbits {S U : Tape A → Tape A} (hs : MeasurePreserving S μ μ)
    (he : ∀ᵐ x ∂μ, R (S x) = U (R x)) (hr : AEMeasurable R μ) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, hr.mk R (S^[n] x) = U^[n] (R x) := by
  have h (n : ℕ) : ∀ᵐ x ∂μ, R (S^[n] x) = U^[n] (R x) := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [ih,(hs.iterate n).quasiMeasurePreserving.ae he] with x hx hy
      rw [iterate_succ_apply',hy,hx,iterate_succ_apply']
  refine ae_all_iff.mpr fun n => ?_
  filter_upwards [h n,(hs.iterate n).quasiMeasurePreserving.ae hr.ae_eq_mk] with x hx hy
  exact hy.symm.trans hx

end ToralAbC.Nested.Descent.Shift
