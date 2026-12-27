import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option warningAsError true
open MeasureTheory Set Filter
namespace ToralAbC.Nested.DualGauge.Native
variable {X A : Type} [MeasurableSpace X] [MeasurableSpace A]
variable [MeasurableSingletonClass A] [Countable A]
def stableColor (L : ℕ → X → A) (a : A) : Set X :=
  {x | ∃ N : ℕ, ∀ n ≥ N, L n x = a}
omit [Countable A] in
theorem measurableSet_stableColor {L : ℕ → X → A} (hL : ∀ n, Measurable (L n)) (a : A) :
    MeasurableSet (stableColor L a) := by
  have he : stableColor L a = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, (L n) ⁻¹' {a} := by
    ext x
    simp [stableColor]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    (hL n) (measurableSet_singleton a)
omit [MeasurableSpace X] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem stableColor_unique {L : ℕ → X → A} {x : X} {a b : A}
    (ha : x ∈ stableColor L a) (hb : x ∈ stableColor L b) : a = b := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact (hi (max i j) (Nat.le_max_left _ _)).symm.trans (hj _ (Nat.le_max_right _ _))
noncomputable def limitColor (L : ℕ → X → A) (default : A) (x : X) : A := by
  classical
  exact if h : ∃ a, x ∈ stableColor L a then h.choose else default
omit [MeasurableSpace X] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem limitColor_of_mem {L : ℕ → X → A} (default : A) {x : X} {a : A}
    (h : x ∈ stableColor L a) : limitColor L default x = a := by
  classical
  unfold limitColor
  split
  · rename_i hex
    exact stableColor_unique hex.choose_spec h
  · rename_i hn
    exact (hn ⟨a,h⟩).elim
theorem measurable_limitColor {L : ℕ → X → A} (hL : ∀ n, Measurable (L n)) (default : A) :
    Measurable (limitColor L default) := by
  classical
  intro s hs
  have he : limitColor L default ⁻¹' s =
      (⋃ a, ⋃ _ : a ∈ s, stableColor L a) ∪
      (if default ∈ s then (⋃ a, stableColor L a)ᶜ else ∅) := by
    ext x
    simp only [mem_preimage,mem_union,mem_iUnion]
    by_cases hx : ∃ a, x ∈ stableColor L a
    · obtain ⟨a,ha⟩ := hx
      rw [limitColor_of_mem default ha]
      by_cases hd : default ∈ s
      · simp [hd]
        exact ⟨fun h => Or.inl ⟨a,h,ha⟩, fun h => h.elim (fun ⟨b,hb,he⟩ => stableColor_unique he ha ▸ hb) (fun nh => (nh a ha).elim)⟩
      · simp [hd]
        exact ⟨fun h => ⟨a,h,ha⟩, fun ⟨b,hb,he⟩ => stableColor_unique he ha ▸ hb⟩
    · by_cases hd : default ∈ s <;>
        simp [limitColor,hd,show ∀ a, x ∉ stableColor L a from fun a ha => hx ⟨a,ha⟩]
  rw [he]
  apply MeasurableSet.union
  · exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => measurableSet_stableColor hL a
  · split
    · exact (MeasurableSet.iUnion fun a => measurableSet_stableColor hL a).compl
    · exact MeasurableSet.empty
omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem ae_eventual_limitColor {L : ℕ → X → A} {μ : Measure X}
    (default : A)
    (h : (∑' n, μ {x | L n x ≠ L (n+1) x}) ≠ ⊤) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, L n x = limitColor L default x := by
  filter_upwards [ae_eventually_notMem (s := fun n => {x | L n x ≠ L (n+1) x}) h] with x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp hx
  have hc (n : ℕ) (hn : N ≤ n) : L n x = L N x := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (not_not.mp (hN n hn)).symm.trans ih
  exact eventually_atTop.mpr ⟨N,fun n hn =>
    (hc n hn).trans (limitColor_of_mem default (show x ∈ stableColor L (L N x) from ⟨N,hc⟩)).symm⟩
#print axioms ae_eventual_limitColor
#print axioms measurable_limitColor
end ToralAbC.Nested.DualGauge.Native

