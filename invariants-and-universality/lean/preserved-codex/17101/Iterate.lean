import Linear
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace IU17101

open Filter Topology

/-- Iterating a Borel correction that halves the defect gives a homomorphism.
The bound on its displacement is the sum of the geometric movement bounds. -/
theorem iterate_defect (G Q : MG) [CompactSpace Q] (π : Representation Q)
    (hi : Function.Injective π.map) (D : ℝ) (hD : 0 < D)
    (step : ∀ (d : ℝ), 0 < d → d ≤ D → ∀ f : G → Q,
      @Measurable G Q (borel G) (borel Q) f →
      (∀ x y, ‖π.map (f (x * y)) - π.map (f x * f y)‖ ≤ d) →
      ∃ g : G → Q, @Measurable G Q (borel G) (borel Q) g ∧
        (∀ x y, ‖π.map (g (x * y)) - π.map (g x * g y)‖ ≤ d / 2) ∧
        (∀ x, ‖π.map (g x) - π.map (f x)‖ ≤ 2 * d))
    (f : G → Q) (hf : @Measurable G Q (borel G) (borel Q) f)
    (hdef : ∀ x y, ‖π.map (f (x * y)) - π.map (f x * f y)‖ ≤ D) :
    ∃ g : G →* Q, ∀ x, ‖π.map (g x) - π.map (f x)‖ ≤ 4 * D := by
  let d (n : ℕ) := D * (1 / 2 : ℝ) ^ n
  have d0 : d 0 = D := by simp [d]
  have dsucc (n : ℕ) : d (n + 1) = d n / 2 := by unfold d; rw [pow_succ]; ring
  have dlim : Tendsto d atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (one_half_pos.le : (0 : ℝ) ≤ 1 / 2) one_half_lt_one
    simpa only [mul_zero] using h.const_mul D
  -- Keep the defect bound and measurability in the type at each stage.
  let S (n : ℕ) := {u : G → Q // @Measurable G Q (borel G) (borel Q) u ∧
    ∀ x y, ‖π.map (u (x * y)) - π.map (u x * u y)‖ ≤ d n}
  have advance (n : ℕ) (u : S n) : ∃ v : S (n + 1),
      ∀ x, ‖π.map (v.val x) - π.map (u.val x)‖ ≤ 2 * d n := by
    have hp : 0 < d n := mul_pos hD (pow_pos one_half_pos n)
    have hb : d n ≤ D :=
      mul_le_of_le_one_right hD.le (pow_le_one₀ one_half_pos.le one_half_lt_one.le)
    obtain ⟨g, hg, he, hmove⟩ := step (d n) hp hb u.val u.property.1 u.property.2
    rw [← dsucc] at he
    exact ⟨⟨g, hg, he⟩, hmove⟩
  choose F hF using advance
  let start : S 0 := ⟨f, hf, by rw [d0]; exact hdef⟩
  let s : ∀ n, S n := Nat.rec (motive := S) start F
  let w (x : G) (n : ℕ) := π.map ((s n).val x)
  have move (x : G) (n : ℕ) : dist (w x n) (w x (n + 1)) ≤ 2 * D * (1 / 2) ^ n := by
    rw [dist_comm, dist_eq_norm, mul_assoc]
    exact hF n (s n) x
  -- Take the pointwise limit in the ambient algebra, then use compactness
  -- of the image to lift it to the group.
  have limit (x : G) : ∃ y : Q, Tendsto (w x) atTop (𝓝 (π.map y)) := by
    have : CompleteSpace π.E := FiniteDimensional.complete ℝ π.E
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric _ _ one_half_lt_one (move x))
    have hin : a ∈ Set.range π.map := (isCompact_range π.cont).isClosed.mem_of_tendsto ha
      (Eventually.of_forall fun n => ⟨(s n).val x, rfl⟩)
    obtain ⟨y, rfl⟩ := hin
    exact ⟨y, ha⟩
  choose g hg using limit
  have hmul (x y : G) : g (x * y) = g x * g y := by
    apply hi
    rw [map_mul]
    have ht := (hg (x * y)).dist ((hg x).mul (hg y))
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    refine le_of_tendsto_of_tendsto' ht dlim fun n => ?_
    have hn := (s n).property.2 x y
    rw [map_mul] at hn
    rw [dist_eq_norm]
    exact hn
  refine ⟨MonoidHom.mk' g hmul, fun x => ?_⟩
  have h := dist_le_of_le_geometric_of_tendsto₀ _ _ one_half_lt_one (move x) (hg x)
  rw [dist_comm, dist_eq_norm] at h
  exact h.trans_eq (by ring)

end IU17101
