import IU1077Mix

set_option autoImplicit false
open scoped Classical symmDiff Topology
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter MeasurableSpace

variable {G K : Type} [Group G]

def stepSize (n : ℕ) : ℝ := (1/2 : ℝ)^n

def Step (n : ℕ) (a b : Pair G → Shots G) : Prop :=
  MeasurePreserving a (pairs G) (fair G) ∧ MeasurePreserving b (pairs G) (fair G) ∧
  ∀ g, (pairs G).real {p | a p g ≠ b p g} ≤ stepSize n

omit [Group G] in
theorem step_event (E : Set (Shots G)) (m : MeasurableSet E) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a b, Step (G := G) n a b →
      (pairs G).real {p | a p ∈ E ∧ b p ∉ E} < ε := by
  obtain ⟨s,B,mB,hB⟩ := close_cylinder E m (show 0 < ε / 3 by linarith)
  let C := cylinder (α := fun _ : G => Bool) s B
  have mc : MeasurableSet C := mB.cylinder s
  have hz : Tendsto (fun n => (s.card : ℝ) * stepSize n) atTop (𝓝 0) := by
    simpa only [stepSize,mul_zero] using (tendsto_const_nhds (x := (s.card : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  filter_upwards [(tendsto_order.mp hz).2 (ε / 3) (by linarith)] with n hn
  intro a b h
  let F (g : G) := {p | a p g ≠ b p g}
  have hh : (pairs G).real (⋃ g ∈ s, F g) ≤ (s.card : ℝ) * stepSize n := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun g _ => h.2.2 g)
  have hs : {p | a p ∈ E ∧ b p ∉ E} ⊆
      (a ⁻¹' (C ∆ E) ∪ b ⁻¹' (C ∆ E)) ∪ (⋃ g ∈ s, F g) := by
    intro p hp
    by_cases hc : a p ∈ C
    · by_cases hd : b p ∈ C
      · exact Or.inl (Or.inr (mem_symmDiff.mpr (Or.inl ⟨hd,hp.2⟩)))
      right
      by_contra hne
      have heq : s.restrict (a p) = s.restrict (b p) := by
        funext g
        exact by_contra fun hg => hne (mem_iUnion₂.mpr ⟨g,g.property,hg⟩)
      exact hd (show s.restrict (b p) ∈ B from heq ▸ (show s.restrict (a p) ∈ B from hc))
    exact Or.inl (Or.inl (mem_symmDiff.mpr (Or.inr ⟨hp.1,hc⟩)))
  apply lt_of_le_of_lt ((measureReal_mono (μ := pairs G) hs).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) hh)))
  rw [h.1.measureReal_preimage (mc.symmDiff m).nullMeasurableSet,
    h.2.1.measureReal_preimage (mc.symmDiff m).nullMeasurableSet]
  change (fair G).real (C ∆ E) < ε / 3 at hB
  linarith

omit [Group G] in
theorem step_discrete [Countable K] (f : Shots G → K)
    (m : ∀ k, MeasurableSet {x | f x = k}) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a b, Step (G := G) n a b →
      (pairs G).real {p | f (a p) ≠ f (b p)} < ε := by
  let T (s : Finset K) := {x | f x ∈ s}
  have h : Monotone T := fun _ _ h _ hx => h hx
  have hh := tendsto_measure_iUnion_atTop (μ := fair G) h
  have hu : (⋃ s, T s) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨{f x},Finset.mem_singleton_self _⟩
  rw [hu,measure_univ] at hh
  have hh' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hh
  obtain ⟨s,hs⟩ := ((tendsto_order.mp hh').1 (1 - ε / 2) (by simp; linarith)).exists
  change 1 - ε / 2 < (fair G).real (T s) at hs
  have mt : MeasurableSet (T s) := by
    have heq : T s = ⋃ k ∈ s, {x | f x = k} := by ext; simp [T]
    rw [heq]
    exact MeasurableSet.biUnion s.countable_toSet (fun k _ => m k)
  let δ := ε / (2 * ((s.card : ℝ) + 1))
  have hd : 0 < δ := by unfold δ; positivity
  have small : (s.card : ℝ) * δ < ε / 2 := by
    have ha := div_mul_cancel₀ ε (show 2 * ((s.card : ℝ) + 1) ≠ 0 by positivity)
    unfold δ at *
    nlinarith
  filter_upwards [(eventually_all_finset s).mpr (fun k _ => step_event _ (m k) δ hd)] with n hn
  intro a b hab
  let U (k : K) := {p | a p ∈ {x | f x = k} ∧ b p ∉ {x | f x = k}}
  have heq : {p | f (a p) ≠ f (b p)} ⊆ a ⁻¹' (T s)ᶜ ∪ (⋃ k ∈ s, U k) := by
    intro p hp
    by_cases ha : f (a p) ∈ s
    · exact Or.inr (mem_iUnion₂.mpr ⟨_,ha,rfl,fun hw => hp (Eq.symm hw)⟩)
    exact Or.inl ha
  have hb : (pairs G).real (⋃ k ∈ s, U k) ≤ s.card • δ :=
    (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun k hk => (hn k hk a b hab).le)
  apply lt_of_le_of_lt ((measureReal_mono (μ := pairs G) heq).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hb)))
  rw [hab.1.measureReal_preimage mt.compl.nullMeasurableSet,
    measureReal_compl mt,probReal_univ,nsmul_eq_mul]
  linarith

end
end IU1077
