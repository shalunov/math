module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The decreasing-tail midpoint argument does not require weak topology. -/

public section
open scoped Topology
open Set Filter

namespace InvariantsUniversality.Transport.FiniteObservable

/-- In a Hilbert space, choose from each of a decreasing sequence of nonempty
midpoint-stable sets with uniformly bounded infimal norm, so the choices
converge strongly. The sets need not be norm-closed. -/
theorem exists_convergent_midpoint_choices {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (hpar : ∀ x y : E, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2))
    (C : ℕ → Set E)
    (hC : Antitone C)
    (hmid : ∀ n, ∀ x ∈ C n, ∀ y ∈ C n, (1 / 2 : ℝ) • (x + y) ∈ C n)
    (B : ℝ) (hb : ∀ n, ∃ x ∈ C n, ‖x‖ ^ 2 ≤ B) :
    ∃ (u : ℕ → E) (v : E), (∀ n, u n ∈ C n) ∧ Tendsto u atTop (𝓝 v) := by
  classical
  let e : ℕ → ℝ := fun n => 1 / (n + 1)
  let m : ℕ → ℝ := fun n => ⨅ x : C n, ‖(x : E)‖ ^ 2
  have hnonempty (n : ℕ) : Nonempty (C n) := by
    obtain ⟨x, hx, _⟩ := hb n
    exact ⟨⟨x, hx⟩⟩
  have hbelow (n : ℕ) : BddBelow (range fun x : C n => ‖(x : E)‖ ^ 2) :=
    ⟨0, fun _ ⟨x, hx⟩ => hx ▸ sq_nonneg _⟩
  have hbound {n : ℕ} {x : E} (hx : x ∈ C n) : m n ≤ ‖x‖ ^ 2 :=
    ciInf_le (hbelow n) ⟨x, hx⟩
  have hmono : Monotone m := by
    intro i j hij
    let : Nonempty (C j) := hnonempty j
    exact le_ciInf fun x => hbound (hC hij x.property)
  have hB : BddAbove (range m) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx, hbx⟩ := hb n
    exact (hbound hx).trans hbx
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hchoice (n : ℕ) : ∃ x ∈ C n, ‖x‖ ^ 2 < m n + e n := by
    let : Nonempty (C n) := hnonempty n
    obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (m n) (he n))
    exact ⟨x, x.property, hx⟩
  choose u hu hu' using hchoice
  have hdiff (i j : ℕ) (hij : i ≤ j) :
      ‖u i - u j‖ ^ 2 ≤ 2 * (m j - m i) + 2 * (e i + e j) := by
    have hm := hbound (hmid i (u i) (hu i) (u j) (hC hij (hu j)))
    have hpara := hpar (u i) (u j)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hm
    nlinarith [hu' i, hu' j]
  let b : ℝ := ⨆ n, m n
  have hb₁ (n : ℕ) : m n ≤ b := le_ciSup hB n
  have hb₂ : Tendsto m atTop (𝓝 b) := tendsto_atTop_ciSup hmono hB
  have he₂ : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    have hd : 0 < ε ^ 2 / 8 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hb₂.eventually (lt_mem_nhds (sub_lt_self b hd))).and (he₂.eventually (gt_mem_nhds hd)))
    refine ⟨N, fun n hn => ?_⟩
    have h₁ := (hN N le_rfl).1
    have h₂ := (hN N le_rfl).2
    have h₃ := (hN n hn).2
    have hdiff' := hdiff N n hn
    rw [dist_comm, dist_eq_norm]
    by_contra! hneg
    nlinarith [hb₁ n, sq_nonneg (‖u N - u n‖ - ε)]
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨u, v, hu, hv⟩

end InvariantsUniversality.Transport.FiniteObservable

