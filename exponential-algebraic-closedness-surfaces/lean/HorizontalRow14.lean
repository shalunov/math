module
public import HorizontalChain14
public import JointCapture14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace EAC.ResultI.Count.HP.Geo.HorizontalChain14
open Uniform.SurfaceSigns Uniform.Capture14
def rowFn (F : Space 2 → ℝ) (b : ℕ) (t : ℝ) (z : ℝ) :=
  iteratedDeriv b (fun v => F ![z,v]) t

theorem dx_word (F : Space 2 → ℝ) (a b : ℕ) (x t : ℝ) :
    dx (Uniform.SurfaceSigns.mixed F (word a b)) x t =
      iteratedDeriv (a+1) (rowFn F b t) x := by
  unfold dx Uniform.SurfaceSigns.delta
  simp only [update_base,Matrix.cons_val_zero,word_iter]
  rw [iteratedDeriv_succ]
  rfl

/-- All lower orders plus the entire next horizontal row, with a constant
chosen before the chart, the parameter, and the vertical order. -/
theorem row_advance (k E A Q : ℕ) (hE : 1 ≤ E) :
    ∃ C : ℕ, ∀ (F : Space 2 → ℝ) (X : ℝ → ℝ) (b : ℕ) (s t : ℝ),
      ContDiffAt ℝ (k+1 : ℕ) (rowFn F b t) (X s) →
      ContDiffAt ℝ (k+1 : ℕ) X s →
      (∀ i, 1 ≤ i → i ≤ k+1 → |iteratedDeriv i X s| ≤ E) →
      (∀ j ≤ k, |Uniform.SurfaceSigns.mixed F (word j b) ![X s,t]| ≤ A) →
      |deriv X s * dx (Uniform.SurfaceSigns.mixed F (word k b)) (X s) t| ≤ Q →
      ∀ j ≤ k+1, |Uniform.SurfaceSigns.mixed (F ∘ horizontal X) (word j b) ![s,t]| ≤ C := by
  let bound (j : ℕ) := Fintype.card (OrderedFinpartition j) * (E^j*(A+(Q+E*A)))
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun i : Fin (k+2) => A + bound i.val)
  refine ⟨C,?_⟩
  intro F X b s t hg hx hb hl hc j hj
  have H : A + bound j ≤ C := hC (mem_range_self (⟨j,by omega⟩ : Fin (k+2)))
  have hlo (i) (hi : i ≤ k) : |iteratedDeriv i (rowFn F b t) (X s)| ≤ A := by
    change |iteratedDeriv i (fun z => iteratedDeriv b (fun v => F ![z,v]) t) (X s)| ≤ A
    simpa only [word_iter] using hl i hi
  rw [word_horizontal]
  change |iteratedDeriv j (rowFn F b t ∘ X) s| ≤ C
  cases j with
  | zero =>
    have h0 := hlo 0 (by omega)
    simpa using h0.trans (show (A : ℝ) ≤ C by exact_mod_cast (by omega : A ≤ C))
  | succ j =>
    have hl' (i) (hi : i ≤ j) := hlo i (by omega)
    have cap : |deriv X s * iteratedDeriv (j+1) (rowFn F b t) (X s)| ≤ (Q+E*A : ℕ) := by
      by_cases e : j=k
      · subst j
        rw [dx_word] at hc
        exact hc.trans (by exact_mod_cast Nat.le_add_right Q (E*A))
      have hx1 := hb 1 (by omega) (by omega)
      rw [iteratedDeriv_one] at hx1
      rw [abs_mul]
      exact (mul_le_mul hx1 (hlo (j+1) (by omega)) (abs_nonneg _) (by positivity)).trans (by
        push_cast; linarith [show (0 : ℝ) ≤ Q by positivity])
    have hc' : (↑(j+1) : ℕ∞ω) ≤ ↑(k+1) := by exact_mod_cast hj
    have e := captured_chain (hg.of_le hc') (hx.of_le hc') (E:=(E:ℝ)) (A:=(A:ℝ)) (Q:=(Q+E*A:ℕ))
      (by exact_mod_cast hE) (by positivity) (by positivity)
      (fun i hi hi' => hb i hi (by omega)) hl' cap
    have h : bound (j+1) ≤ C := by omega
    refine e.trans ?_
    exact_mod_cast h

/-- In particular, row 1, column 1 is the actual mixed derivative after
capture, without any reliance on the old weak order-one coherence guard. -/
theorem first_mixed {F : Space 2 → ℝ} {X : ℝ → ℝ} {s t : ℝ}
    (hg : DifferentiableAt ℝ (rowFn F 1 t) (X s)) (hx : DifferentiableAt ℝ X s) :
    Uniform.SurfaceSigns.mixed (F ∘ horizontal X) (word 1 1) ![s,t] =
      deriv X s * dx (Uniform.SurfaceSigns.mixed F (word 0 1)) (X s) t := by
  rw [word_horizontal,dx_word]
  have e : rowFn F 1 t = (fun z => deriv (fun v => F ![z,v]) t) := by funext z;simp [rowFn]
  simpa only [e,Nat.zero_add,iteratedDeriv_one,mul_comm] using deriv_comp s hg hx

end EAC.ResultI.Count.HP.Geo.HorizontalChain14
