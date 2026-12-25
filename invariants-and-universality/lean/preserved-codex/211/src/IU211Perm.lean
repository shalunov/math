import IU211Flip

/-! Least-Supports.tex 85–96 and 143–148. The permutation joins in mixed coordinates. -/
open Set Function Filter MeasureTheory
noncomputable section
namespace InvariantsUniversality.RowCore
open InvariantsUniversality.RowPermutation

/-- Pinning two independent arrays with the same random head has the law of
retaining the head of the first array in the second one. -/
theorem relative_mix (F : Window) :
    relative F = (μ.prod μ).map (fun z => (z.1, mix (↑F) z.1 z.2)) := by
  let glue (z : Read F × Ω) := pin F z.1 z.2
  have mg : Measurable glue := pin_meas measurable_fst measurable_snd
  have e : (((headLaw F).prod μ).prod μ).map (Prod.map glue id) = μ.prod μ := by
    rw [← Measure.map_prod_map _ _ mg measurable_id,Measure.map_id]
    exact congrArg (fun ν : Measure Ω => ν.prod μ) (split_law F)
  have m := measurable_fst.prodMk (mix_meas (X := Ω × Ω) (↑F) measurable_fst measurable_snd)
  rw [relative, ← Measure.prodAssoc_prod,
    Measure.map_map (both_m F) MeasurableEquiv.prodAssoc.measurable]
  conv_rhs => rw [← e,Measure.map_map m (mg.prodMap measurable_id)]
  congr 1
  funext z
  refine Prod.ext rfl ?_
  funext i
  change pin F z.1.1 z.2 i = mix (↑F) (pin F z.1.1 z.1.2) z.2 i
  by_cases hi : i ∈ F <;> simp [mix,pin,hi]

variable {κ : Type*} {part : ℕ → κ} {F : Window} {f : Ω → C}

theorem perm_private_collision (inf : ∀ i, {j | part j = part i}.Infinite)
    (mf : Measurable f) {p : ℝ}
    (h : ∀ σ : Perm, (∀ i, part (σ i) = part i) → (∀ i ∈ F, σ i = i) →
      {i | σ i ≠ i}.Finite → p ≤ μ.real {x | f x = f (act σ x)}) :
    p ≤ (μ.prod μ).real {z | f z.1 = f (mix (↑F) z.1 z.2)} := by
  obtain ⟨g,hg⟩ := growing inf F
  have hc : p ≤ (relative F).real (diag f) := by
    apply collision hg mf
    exact Eventually.of_forall fun n => h _ (hg n).within
      (fun i hi => (hg n).fixes (Finset.mem_union_right _ hi) (by simp [hi])) (hg n).finite
  have m := measurable_fst.prodMk (mix_meas (X := Ω × Ω) (↑F) measurable_fst measurable_snd)
  have md : MeasurableSet (diag f) :=
    measurableSet_eq_fun (mf.comp measurable_fst) (mf.comp measurable_snd)
  rw [relative_mix,measureReal_def, Measure.map_apply m md] at hc
  exact hc

theorem perm_collision (inf : ∀ i, {j | part j = part i}.Infinite) (mf : Measurable f) {ε : ℝ}
    (h : ∀ σ : Perm, (∀ i, part (σ i) = part i) → (∀ i ∈ F, σ i = i) →
      1-ε ≤ μ.real {x | f x = f (act σ x)}) :
    1-ε ≤ (μ.prod μ).real {z | f z.1 = f (mix (↑F) z.1 z.2)} :=
  perm_private_collision inf mf fun σ hw hf _ => h σ hw hf

theorem perm_private_zero_one (inf : ∀ i, {j | part j = part i}.Infinite)
    {B : Set Ω} (mb : MeasurableSet B) (d : DependsOn (fun x => x ∈ B) (↑F : Set ℕ)ᶜ)
    (inv : ∀ σ : Perm, (∀ i, part (σ i) = part i) → (∀ i ∈ F, σ i = i) →
      {i | σ i ≠ i}.Finite → ∀ᵐ x ∂μ, x ∈ B ↔ act σ x ∈ B) : μ B = 0 ∨ μ Bᶜ = 0 := by
  apply private_zero_one act (fun σ => (∀ i, part (σ i) = part i) ∧
    (∀ i ∈ F, σ i = i) ∧ {i | σ i ≠ i}.Finite) mb d
    (fun σ h => inv σ h.1 h.2.1 h.2.2)
  exact fun _ mf h => perm_private_collision inf mf fun σ hw hf hs => h σ ⟨hw,hf,hs⟩

theorem perm_zero_one (inf : ∀ i, {j | part j = part i}.Infinite)
    {B : Set Ω} (mb : MeasurableSet B) (d : DependsOn (fun x => x ∈ B) (↑F : Set ℕ)ᶜ)
    (inv : ∀ σ : Perm, (∀ i, part (σ i) = part i) → (∀ i ∈ F, σ i = i) →
      ∀ᵐ x ∂μ, x ∈ B ↔ act σ x ∈ B) : μ B = 0 ∨ μ Bᶜ = 0 :=
  perm_private_zero_one inf mb d fun σ hw hf _ => inv σ hw hf

end InvariantsUniversality.RowCore
