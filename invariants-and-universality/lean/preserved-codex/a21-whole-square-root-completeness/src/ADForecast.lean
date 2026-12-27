import ADReversal

/-! Finite-window forecasts for almost every pair in the graph of any
measurable reversal of the shift, controlling both half-orbits at once. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift

open scoped Classical
variable {A : Type}

def errors (C : Code A) (x y : Tape A) (z : ℤ) :=
  C.run (fun i => x (i+z)) ≠ y (-z)

def count (C : Code A) (x y : Tape A) (w : ℕ → ℤ) (n : ℕ) :=
  ((Finset.range n).filter fun i => errors C x y (w i)).card

def forecasts (C : Code A) (x y : Tape A) (a : ℝ) : Prop :=
  ∀ n : ℕ, (count C x y (fun i => i) n : ℝ) ≤ n*a ∧
    (count C x y (fun i => -i) n : ℝ) ≤ n*a

theorem count_le {C : Code A} {x y : Tape A} {w : ℕ → ℤ} {a : ℝ}
    {S : Tape A → Tape A} {f : Tape A → A}
    (hs : ∀ i j, S^[i] x j = x (j+w i)) (ht : ∀ i, f (S^[i] x) = y (-w i))
    (hm : mistakes S f a x C) (n : ℕ) : (count C x y w n : ℝ) ≤ n*a := by
  apply le_trans _ (hm n)
  unfold count
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : (S^[i] x ∈ {z | C.run z ≠ f z}) ↔ errors C x y (w i) := by
    change (C.run (S^[i] x) ≠ f (S^[i] x)) ↔ _
    rw [ht,show S^[i] x = fun j => x (j+w i) from funext (hs i)]
    rfl
  simp only [Set.indicator_apply,he,le_refl]

variable [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] {μ : Measure (Tape A)} [IsProbabilityMeasure μ]
  {R : Tape A → Tape A}

theorem reversal_forecasts (hs : MeasurePreserving step μ μ)
    (hr : AEMeasurable R μ) (he : ∀ᵐ x ∂μ, R (step x) = back (R x)) :
    ∀ᵐ x ∂μ, ∀ a : ℝ, 0 < a → ∃ C : Code A, forecasts C x (R x) a := by
  let f (x : Tape A) := hr.mk R x 0
  have hf : Measurable f := (measurable_pi_apply 0).comp hr.measurable_mk
  filter_upwards [ae_each hs hf,ae_orbits hs he hr,
    ae_orbits (back_preserves hs) (reverse_back hs he) hr] with x hx h₁ h₂
  intro a ha
  obtain ⟨C,hu,hv⟩ := hx a ha
  refine ⟨C,fun n => ⟨count_le (step_val x) ?_ hu n,count_le ?_ ?_ hv n⟩⟩
  · intro i
    simp [f,h₁,back_val]
  · intro i j
    rw [back_val,sub_eq_add_neg]
  · intro i
    simp [f,h₂,step_val]

end ToralAbC.Nested.Descent.Shift
