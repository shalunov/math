import IURowPermutation211
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Baire.BaireMeasurable

/-! Least-Supports.tex 132–140. Obtain small displacement at every positive
tolerance via Borel classes of approximate index tests and the Baire theorem.
The countable bank need only contain the transported label almost everywhere
for each parameter separately. No ordering of the bank is preserved. -/
open Set Filter MeasureTheory InvariantsUniversality.RowPermutation
open scoped Topology symmDiff
noncomputable section
namespace InvariantsUniversality.RowCore.Small

variable {P : Type*} {A : Set (Set Ω)}

/-- Failure to certify a matching label by the first n bank tests. -/
def bad (E : ℕ → Set Ω) (c : Σ n : ℕ, Fin n → A) :=
  (⋃ i : Fin c.1, E i.val)ᶜ ∪ ⋃ i : Fin c.1, E i.val ∆ (c.2 i).val

lemma approximate (d : μ.MeasureDense A) (E : ℕ → Set Ω) (m : ∀ i, MeasurableSet (E i))
    (total : ∀ᵐ x ∂μ, ∃ i, x ∈ E i) {ε : ℝ} (he : 0 < ε) :
    ∃ c : Σ n : ℕ, Fin n → A, μ.real (bad E c) < ε := by
  let S (n : ℕ) := ⋃ i : Fin n, E i.val
  have mono : Monotone S := by
    intro n l h x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨Fin.castLE h i,hi⟩
  have full : μ.real (⋃ n, S n) = 1 := by
    rw [← probReal_univ (μ := μ)]
    apply measureReal_congr
    filter_upwards [total] with x hx
    obtain ⟨i,hi⟩ := hx
    exact propext ⟨fun _ => trivial, fun _ => mem_iUnion.mpr
      ⟨i+1,mem_iUnion.mpr ⟨⟨i,Nat.lt_succ_self i⟩,hi⟩⟩⟩
  have t : Tendsto (fun n => μ.real (S n)) atTop (𝓝 1) := by
    rw [← full]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop mono)
  obtain ⟨n,hn⟩ := (t.eventually_const_lt (show 1 - ε/2 < 1 by linarith)).exists
  let δ := ε / (2 * (n+1 : ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  choose b hb err using fun i : Fin n =>
    d.approx (E i.val) (m _) (measure_ne_top _ _) δ hd
  refine ⟨⟨n, fun i => ⟨b i,hb i⟩⟩, ?_⟩
  change μ.real ((S n)ᶜ ∪ ⋃ i : Fin n, E i.val ∆ b i) < ε
  refine (measureReal_union_le _ _).trans_lt ?_
  rw [probReal_compl_eq_one_sub (show MeasurableSet (S n) from
    MeasurableSet.iUnion fun _ => m _)]
  have hsum : μ.real (⋃ i : Fin n, E i.val ∆ b i) ≤ ε / 2 := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun i _ => (ENNReal.toReal_lt_of_lt_ofReal (err i)).le)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hprod : δ * (2 * (n+1 : ℝ)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  linarith

variable [MeasurableSpace P]

lemma measurable_error (d : μ.MeasureDense A) (L : ℕ → Set (P × Ω))
    (m : ∀ i, MeasurableSet (L i)) (c : Σ n : ℕ, Fin n → A) :
    Measurable fun g : P => μ.real (bad (fun i => Prod.mk g ⁻¹' L i) c) := by
  let B := (⋃ i : Fin c.1, L i.val)ᶜ ∪
    ⋃ i : Fin c.1, L i.val ∆ (Prod.snd ⁻¹' (c.2 i).val)
  have mb : MeasurableSet B := (MeasurableSet.iUnion fun _ => m _).compl.union
    (MeasurableSet.iUnion fun i => (m _).symmDiff (measurable_snd (d.measurable _ (c.2 i).property)))
  have h := (measurable_measure_prodMk_left (ν := μ) mb).ennreal_toReal
  simp only [B,preimage_union,preimage_compl,preimage_iUnion,preimage_symmDiff] at h
  exact h

lemma agree (k : ℕ → Ω → C) (a b : Ω → C) (c : Σ n : ℕ, Fin n → A) :
    {x | a x = b x}ᶜ ⊆ bad (fun i => {x | k i x = a x}) c ∪
      bad (fun i => {x | k i x = b x}) c := by
  intro x hx
  by_cases h : ∃ i : Fin c.1, k i.val x = a x
  · obtain ⟨i,hi⟩ := h
    by_cases hm : x ∈ (c.2 i).val
    · have ne : k i.val x ≠ b x := fun e => hx (hi.symm.trans e)
      exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i, mem_symmDiff.mpr (Or.inr ⟨hm,ne⟩)⟩))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, mem_symmDiff.mpr (Or.inl ⟨hi,hm⟩)⟩))
  · exact Or.inl (Or.inl fun e => by obtain ⟨i,hi⟩ := mem_iUnion.mp e; exact h ⟨i,hi⟩)

variable [TopologicalSpace P] [BaireSpace P] [Nonempty P]

/-- A countable cover by Borel sets of small diameter in disagreement probability. -/
lemma small_piece (y : P → Ω → C) (my : Measurable (fun z : P × Ω => y z.1 z.2))
    (k : ℕ → Ω → C) (mk : ∀ i, Measurable (k i))
    (h : ∀ g, ∀ᵐ x ∂μ, ∃ i, k i x = y g x) {ε : ℝ} (he : 0 < ε) :
    ∃ B : Set P, MeasurableSet B ∧ ¬IsMeagre B ∧
      ∀ g ∈ B, ∀ l ∈ B, 1 - ε < μ.real {x | y g x = y l x} := by
  obtain ⟨A,hA,d⟩ := (isSeparable_of_sigmaFinite μ).exists_countable_measureDense
  let _ := hA.to_subtype
  let L (i : ℕ) := {z : P × Ω | k i z.2 = y z.1 z.2}
  have m (i) : MeasurableSet (L i) := measurableSet_eq_fun ((mk i).comp measurable_snd) my
  let E (g : P) (i : ℕ) := Prod.mk g ⁻¹' L i
  let B (c : Σ n : ℕ, Fin n → A) := {g | μ.real (bad (E g) c) < ε/2}
  have cov : ⋃ c, B c = univ := by
    refine eq_univ_of_forall fun g => mem_iUnion.mpr ?_
    exact approximate d (E g) (fun i => measurable_prodMk_left (m i)) (h g) (by positivity)
  obtain ⟨c,hc⟩ : ∃ c, ¬IsMeagre (B c) := by
    by_contra! hall
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (cov ▸ isMeagre_iUnion hall)
  refine ⟨B c, measurableSet_lt (measurable_error d L m c) measurable_const, hc, ?_⟩
  intro g hg l hl
  have me (g : P) : Measurable (y g) := my.comp measurable_prodMk_left
  have bd : μ.real {x | y g x = y l x}ᶜ ≤
      μ.real (bad (E g) c) + μ.real (bad (E l) c) :=
    (measureReal_mono (agree k (y g) (y l) c)).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub (measurableSet_eq_fun (me g) (me l))] at bd
  change μ.real (bad (E g) c) < ε/2 at hg
  change μ.real (bad (E l) c) < ε/2 at hl
  linarith

variable [BorelSpace P]

/-- Translate a residual portion of the same small piece into itself. -/
theorem open_piece (a : P → Ω → Ω) (ma : Measurable (fun z : P × Ω => a z.1 z.2))
    (mp : ∀ g, MeasurePreserving (a g) μ μ)
    (f : Ω → C) (mf : Measurable f) (k : ℕ → Ω → C) (mk : ∀ i, Measurable (k i))
    (h : ∀ g, ∀ᵐ x ∂μ, ∃ i, k i x = f (a g x)) {ε : ℝ} (he : 0 < ε) :
    ∃ U : Set P, IsOpen U ∧ U.Nonempty ∧
    ∀ (t : Ω → Ω), Measurable t → ∀ e : P ≃ₜ P, (∀ g x, a (e g) x = t (a g x)) →
      (U ∩ e ⁻¹' U).Nonempty → 1 - ε < μ.real {x | f x = f (t x)} := by
  obtain ⟨B,mb,big,diam⟩ := small_piece (fun g x => f (a g x)) (mf.comp ma) k mk h he
  obtain ⟨U,ho,hu⟩ := mb.baireMeasurableSet.residualEq_isOpen
  have r : ∀ᶠ g in residual P, g ∈ B ↔ g ∈ U := hu.mem_iff
  refine ⟨U,ho,?_,?_⟩
  · by_contra n
    exact big (r.mono fun g hg h' => n ⟨g,hg.mp h'⟩)
  intro t mt e he' ne
  have r' := (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually r
  obtain ⟨g,⟨hg,eg⟩,h₁,h₂⟩ := (dense_of_mem_residual (r.and r')).inter_open_nonempty _
    (ho.inter (ho.preimage e.continuous)) ne
  have bd := diam g (h₁.mpr hg) (e g) (h₂.mpr eg)
  simp only [he'] at bd
  have mm : MeasurableSet {x | f x = f (t x)} := measurableSet_eq_fun mf (mf.comp mt)
  rw [← (mp g).measureReal_preimage mm.nullMeasurableSet]
  exact bd

end InvariantsUniversality.RowCore.Small
