module
public import SKTZoomScale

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


variable {U : ℕ → ℝ → ℝ} {s x d : ℕ → ℝ}
local notation "ν" => gaussianReal (0:ℝ) 1

theorem zoom_scaled (p : ∀ n, 0 < s n) (q : Tendsto s atTop (𝓝 0))
    (a : ∀ n, heatSmooth (U n)) (j : ∀ n, unitSlope (U n)) (m : ∀ n, Measurable (U n))
    (h : ∀ n, d n ∈ Set.Icc (0:ℝ) 1) (e : Tendsto (fun n => deriv (U n) (x n)) atTop (𝓝 u)) :
    Tendsto (fun n => massResponse ν (zoom (U n) (s n) (x n)) (s n*d n)) atTop (𝓝 (u^2/2)) := by
  have b (n) := zoom_light (m n) (j n) (p n) (x n)
  choose r v w using fun n => response_point (b n) (mul_nonneg (p n).le (h n).1)
  have z : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun n => (v n).1) (fun n => (v n).2.trans
      (mul_le_of_le_one_right (p n).le (h n).2)) q
  apply (zoom_cumulant b (fun n => zoom_unit (j n) (p n) (x n))
    (zoom_limit p q a e) z |>.div_const 2).congr'
  filter_upwards with n
  rw [← w n];ring

theorem cell_asymptotic {s : ℕ → ℝ} (p : ∀ n, 0 < s n) (q : Tendsto s atTop (𝓝 0))
    {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (F : ℝ → ℝ) (_ : heatSmooth F) (_ : unitSlope F) (_ : Measurable F)
      (x : ℝ) (d : ℝ), d ∈ Set.Icc (0:ℝ) 1 →
      |massResponse ν (fun y => F (x+s n*y)) d - (s n)^2*(deriv F x ^ 2/2)| ≤ (s n)^2 * ε := by
  by_contra b
  rw [not_eventually,frequently_atTop'] at b
  push Not at b
  choose k hk U a j m x d hd he using b
  have y : Tendsto k atTop atTop := tendsto_atTop_mono (fun n => (hk n).le) tendsto_id
  obtain ⟨u,_,l,w,e⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).tendsto_subseq
    (x:=fun n => deriv (U n) (x n)) (fun n => abs_le.mp (a n (x n)).1)
  have g := zoom_scaled (s:=s ∘ k ∘ l) (x:=x ∘ l) (fun n => p _) (q.comp (y.comp w.tendsto_atTop))
    (fun n => a (l n)) (fun n => j (l n)) (fun n => m (l n)) (fun n => hd (l n)) e
  have i := (g.sub ((e.pow 2).div_const 2)).abs
  obtain ⟨n,o⟩ := (i.eventually (gt_mem_nhds (by simpa using h))).exists
  apply (he (l n)).not_ge
  rw [zoom_response (m _) (j _) (p _),← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left o.le (sq_nonneg _)

-- REPORTS
end SK
end
end
#check SK.zoom_scaled
#print axioms SK.zoom_scaled
#check SK.cell_asymptotic
#print axioms SK.cell_asymptotic
