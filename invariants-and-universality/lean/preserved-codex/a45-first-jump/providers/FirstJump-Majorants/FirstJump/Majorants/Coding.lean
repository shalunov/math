import FirstJump.Majorants
import FirstJump.Coding.Schedule

/-! # Restrict the majorant family to the actual Coding fields

The continuous map into L comes from the separate cofinal selection step.
The parameter chooses all rows before that step.
-/

noncomputable section
namespace FirstJump.Majorants
open Set MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)

variable {ι : Type} {level : ι → ℕ}
    {B : ι → ((Cantor × Cube) × Cantor × Cantor) → ℝ}
    (F : Family (fairHaar.prod fairHaar) (fun i => (2 : ℝ)⁻¹ ^ level i) B)
    (row : ℕ → ι) (sel : Cantor → F.L)

def Family.codingField : Coding.Field := fun n x => F.H (row n) (sel x)

theorem Family.codingBounds (hr : ∀ n, 1 ≤ n → level (row n) = n) (hs : Continuous sel) :
    Coding.Bounds (F.codingField row sel) where
  weak n _ g := (F.weak (row n) g).comp hs
  unit n _ x := F.unit (row n) (sel x)
  small n hn x := by
    have h := F.norm₁ (row n) (sel x)
    rw [hr n hn] at h
    rw [one_div]
    exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans h)

theorem Family.codingSchedule (hr : ∀ n, 1 ≤ n → level (row n) = n) (hs : Continuous sel) :
    ∃ S : Coding.Schedule, Coding.Good (F.codingField row sel) S :=
  Coding.schedule_exists (F.codingBounds row sel hr hs)

theorem Family.codingDominates (n : ℕ) (x : Cantor) :
    ∀ᵐ w ∂fairHaar.prod fairHaar,
      B (row n) ((sel x).val,w) ≤ F.codingField row sel n x w :=
  F.dominates _ _

/-- Construct the family on the actual fair tapes before restricting it to
any continuous selection and any sequence of rows with the indicated levels. -/
theorem fair_majorants [Countable ι] {D : Type} (cyl : D → Set Cantor)
    (C : ι → Set Cantor) (level : ι → ℕ)
    (run : ι → ℕ → Input Cantor Cantor → Option D)
    (hC : ∀ i, fairHaar (C i) ≠ 0) (ho : ∀ d, IsOpen (cyl d))
    (hw : ∀ i n d, IsOpen {y | run i n y = some d}) :
    ∃ F : Family Coding.ν (fun i => (2 : ℝ)⁻¹ ^ level i) (trimmedB fairHaar cyl C level run),
      ∀ (r : ℕ → ι), (∀ n, 1 ≤ n → level (r n) = n) →
      ∀ (v : Cantor → F.L), Continuous v →
        Coding.Bounds (F.codingField r v) ∧
        ∃ S : Coding.Schedule, Coding.Good (F.codingField r v) S := by
  obtain ⟨A⟩ := (tape_majorants fairHaar cyl C level run hC ho hw).2.2.2
  exact ⟨A, fun r hr v hv => ⟨A.codingBounds r v hr hv, A.codingSchedule r v hr hv⟩⟩

end FirstJump.Majorants
