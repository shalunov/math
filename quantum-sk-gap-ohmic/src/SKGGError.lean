module
public import SKOffDiagonal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {T : (Fin m → History n) → ℝ}

def ggError (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (j : ℕ) (e : Fin m)
    (T : (Fin m → History n) → ℝ) :=
  offAvg Γ β γ X a j e T - offAvg (n:=n) Γ β γ X a j (0:Fin 1) (fun _ => 1) * testAvg Γ β γ X a T

theorem gg_estimate (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern)
    (D : Kern) (k : ℕ) (e : Fin m) (w : Tame T) (u : ∀ x, |T x| ≤ 1) :
    |ggError Γ β γ X a (k+1) e T| ≤ normalizedSpread n Γ β γ X a k +
      2 * ∫ z, diagBill Γ β γ X a D (k+1) z ∂combinedLaw n := by
  have c := centered_error hg hb hn ha γ X k e w u
  have v := test_diag_error hg hb hn ha γ X D (k+1) e w u
  have y := test_diag_error hg hb hn ha γ X D (k+1) (0:Fin 1) (tame_const 1) (by simp)
  rw [test_avg_one hg hb hn ha γ X,mul_one] at y
  have a1 := (mul_le_of_le_one_right (abs_nonneg _) (test_avg_cap hg hb hn ha γ X u)).trans y
  rw [← abs_mul] at a1
  rw [ggError,off_avg hg hb hn ha γ X k e w,off_avg hg hb hn ha γ X k _ (tame_const 1)]
  unfold centeredPairing at c
  obtain ⟨_,_⟩ := abs_le.mp c
  obtain ⟨_,_⟩ := abs_le.mp v
  obtain ⟨_,_⟩ := abs_le.mp a1
  rw [abs_le]
  constructor <;> linarith

-- REPORTS
end SK
end
end
#check SK.gg_estimate
#print axioms SK.gg_estimate
