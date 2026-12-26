import IUCore

/-!
## Conditional masses on the fair binary tree

The mass of an event at a word is its probability conditional on the
corresponding cylinder.  To handle a countable union we bound the
conditional probability of crossing a fixed threshold at a later level.
Dyadic differentiation gives eventual crossing for almost every point
of the union, and continuity from below recovers the desired bound.
-/

set_option autoImplicit false
noncomputable section

namespace IU1082.Conventional.Mass

open Set Filter Topology MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter4.Eggleston hiding Cantor
open scoped Classical

def probability (U : Set Cantor) {n : ℕ} (s : Fin n → Bool) : ℝ :=
  fairHaar.real (cantorPrefixObservations.cell n (Dyadic.pad s) ∩ U) /
    fairHaar.real (cantorPrefixObservations.cell n (Dyadic.pad s))

private abbrev cell {n : ℕ} (s : Fin n → Bool) :=
  cantorPrefixObservations.cell n (Dyadic.pad s)

variable {n : ℕ}

private theorem cell_pos (s : Fin n → Bool) : 0 < fairHaar.real (cell s) :=
  lt_of_le_of_ne measureReal_nonneg (Ne.symm (haar_prefix_real_ne_zero n (Dyadic.pad s)))

private theorem cell_measurable (s : Fin n → Bool) : MeasurableSet (cell s) :=
  cantorPrefixObservations.cell_measurable _ _

private theorem mem_cell (s : Fin n → Bool) (x : Cantor) :
    x ∈ cell s ↔ cantorPrefix n x = s := by
  change cantorPrefix n x = cantorPrefix n (Dyadic.pad s) ↔ _
  have e : cantorPrefix n (Dyadic.pad s) = s := by
    funext i
    simp [cantorPrefix, Dyadic.pad, i.isLt]
  rw [e]

private theorem mem_snoc (s : Fin n → Bool) (b : Bool) (x : Cantor) :
    x ∈ cell (Fin.snoc s b) ↔ x ∈ cell s ∧ x n = b := by
  rw [mem_cell, mem_cell]
  constructor
  · intro h
    constructor
    · funext i
      exact (congrFun h i.castSucc).trans (Fin.snoc_castSucc _ _ _)
    · exact (congrFun h (Fin.last n)).trans (Fin.snoc_last _ _)
  · rintro ⟨rfl, rfl⟩
    exact (Fin.snoc_init_self (α := fun _ => Bool) (cantorPrefix (n+1) x)).symm

private theorem cell_union (s : Fin n → Bool) :
    cell s = cell (Fin.snoc s false) ∪ cell (Fin.snoc s true) := by
  ext x
  rw [Set.mem_union, mem_snoc, mem_snoc]
  cases x n <;> simp

private theorem cell_disjoint (s : Fin n → Bool) :
    Disjoint (cell (Fin.snoc s false)) (cell (Fin.snoc s true)) := by
  refine Set.disjoint_left.mpr (fun x hx hy => ?_)
  exact Bool.false_ne_true (((mem_snoc _ _ _).mp hx).2.symm.trans ((mem_snoc _ _ _).mp hy).2)

theorem nonneg (U : Set Cantor) {n : ℕ} (s : Fin n → Bool) : 0 ≤ probability U s :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem le_one (U : Set Cantor) {n : ℕ} (s : Fin n → Bool) : probability U s ≤ 1 :=
  (div_le_one (cell_pos s)).mpr (measureReal_mono Set.inter_subset_left)

theorem complement {U : Set Cantor} (hm : MeasurableSet U) {n : ℕ} (s : Fin n → Bool) :
    probability Uᶜ s = 1 - probability U s := by
  have e : cell s ∩ Uᶜ = cell s \ (cell s ∩ U) := by
    rw [Set.inter_comm (cell s) U, Set.sdiff_inter_self_eq_sdiff, Set.sdiff_eq]
  change fairHaar.real (cell s ∩ Uᶜ) / fairHaar.real (cell s) =
    1 - fairHaar.real (cell s ∩ U) / fairHaar.real (cell s)
  rw [e, measureReal_sdiff Set.inter_subset_left ((cell_measurable s).inter hm),
    sub_div, div_self (cell_pos s).ne']

theorem split {U : Set Cantor} (hm : MeasurableSet U) {n : ℕ} (s : Fin n → Bool) :
    probability U s =
      (probability U (Fin.snoc s false) + probability U (Fin.snoc s true)) / 2 := by
  let a := cell (Fin.snoc s false)
  let b := cell (Fin.snoc s true)
  have hab : fairHaar.real a = fairHaar.real b := by
    unfold a b cell
    rw [cantorPrefixObservations_cell, cantorPrefixObservations_cell, measureReal_def,
      measureReal_def, haar_cylinder_eq _ (Dyadic.pad (Fin.snoc s false)) (Dyadic.pad (Fin.snoc s true))]
  have hd : Disjoint a b := cell_disjoint s
  have mb : MeasurableSet b := cell_measurable _
  have h : fairHaar.real (cell s) = fairHaar.real b * 2 := by
    rw [cell_union s, measureReal_union hd mb, hab, mul_two]
  have hu : fairHaar.real (cell s ∩ U) = fairHaar.real (a ∩ U) + fairHaar.real (b ∩ U) := by
    rw [cell_union s, Set.union_inter_distrib_right]
    exact measureReal_union (hd.mono Set.inter_subset_left Set.inter_subset_left) (mb.inter hm)
  change fairHaar.real (cell s ∩ U) / fairHaar.real (cell s) =
    (fairHaar.real (a ∩ U) / fairHaar.real a + fairHaar.real (b ∩ U) / fairHaar.real b) / 2
  rw [hu, h, hab, ← add_div, div_mul_eq_div_div]

private theorem one_of_subset {U : Set Cantor} (s : Fin n → Bool) (h : cell s ⊆ U) :
    probability U s = 1 := by
  change fairHaar.real (cell s ∩ U) / fairHaar.real (cell s) = 1
  rw [Set.inter_eq_self_of_subset_left h, div_self (cell_pos s).ne']

private theorem zero_of_disjoint {U : Set Cantor} (s : Fin n → Bool) (h : Disjoint (cell s) U) :
    probability U s = 0 := by
  change fairHaar.real (cell s ∩ U) / fairHaar.real (cell s) = 0
  rw [Set.disjoint_iff_inter_eq_empty.mp h, measureReal_empty, zero_div]

private theorem bit_fixed (i : ℕ) (s : Fin n → Bool) (hi : i < n) :
    probability (Code.bit i).denote s = if s ⟨i, hi⟩ then 1 else 0 := by
  have hx (x : Cantor) (h : x ∈ cell s) : x i = s ⟨i, hi⟩ :=
    congrFun ((mem_cell s x).mp h) ⟨i, hi⟩
  split_ifs with hb
  · exact one_of_subset s fun x h => (hx x h).trans hb
  · exact zero_of_disjoint s (Set.disjoint_left.mpr fun x h h' => hb ((hx x h).symm.trans h'))

private theorem bit_free (i : ℕ) (s : Fin n → Bool) (hi : n ≤ i) :
    probability (Code.bit i).denote s = 1 / 2 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [split (Code.bit i).measurable, bit_fixed _ _ (Nat.lt_succ_self i),
      bit_fixed _ _ (Nat.lt_succ_self i)]
    change ((if (Fin.snoc s false : Fin (i+1) → Bool) (Fin.last i) then 1 else 0) +
      (if (Fin.snoc s true : Fin (i+1) → Bool) (Fin.last i) then 1 else 0)) / (2 : ℝ) = 1 / 2
    simp
  | of_succ k _ ih =>
    rw [split (Code.bit i).measurable, ih, ih]
    norm_num

theorem bit (i : ℕ) {n : ℕ} (s : Fin n → Bool) :
    probability (Code.bit i).denote s =
      if hi : i < n then (if s ⟨i, hi⟩ then 1 else 0) else 1 / 2 := by
  by_cases hi : i < n
  · rw [dite_eq_left hi]
    exact bit_fixed i s hi
  · rw [dite_eq_right hi]
    exact bit_free i s (Nat.le_of_not_gt hi)

private theorem prefix_probability (U : Set Cantor) (k : ℕ) (x : Cantor) :
    probability U (cantorPrefix k x) = cantorPrefixObservations.density fairHaar U k x := by
  have e : cell (cantorPrefix k x) = cantorPrefixObservations.cell k x := by
    ext y
    exact mem_cell _ _
  change fairHaar.real (cell (cantorPrefix k x) ∩ U) / fairHaar.real (cell (cantorPrefix k x)) = _
  rw [e]
  rfl

private def crosses (f : ∀ {m : ℕ}, (Fin m → Bool) → ℝ) (c : ℝ) (k : ℕ) : Set Cantor :=
  {x | c ≤ f (cantorPrefix k x)}

private theorem crosses_measurable (f : ∀ {m : ℕ}, (Fin m → Bool) → ℝ) (c : ℝ) (k : ℕ) :
    MeasurableSet (crosses f c k) := by
  have hm : Measurable (cantorPrefix k) := measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  exact hm (Set.to_countable {s : Fin k → Bool | c ≤ f s}).measurableSet

/-- At every later level, the starting value bounds the threshold times
the conditional mass of the words whose value reaches that threshold. -/
private theorem level_bound (f : ∀ {m : ℕ}, (Fin m → Bool) → ℝ)
    (h0 : ∀ {m : ℕ} (s : Fin m → Bool), 0 ≤ f s)
    (sup : ∀ {m : ℕ} (s : Fin m → Bool),
      (f (Fin.snoc s false) + f (Fin.snoc s true)) / 2 ≤ f s)
    {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (s : Fin n → Bool) (hk : n ≤ k) :
    c * probability (crosses f c k) s ≤ f s := by
  induction hk using Nat.decreasingInduction with
  | self =>
    by_cases h : c ≤ f s
    · exact (mul_le_of_le_one_right hc (le_one _ s)).trans h
    · have hd : Disjoint (cell s) (crosses f c k) := by
        refine Set.disjoint_left.mpr fun x hx he => ?_
        change c ≤ f (cantorPrefix k x) at he
        rw [(mem_cell s x).mp hx] at he
        exact h he
      rw [zero_of_disjoint s hd, mul_zero]
      exact h0 s
  | of_succ m _ ih =>
    rw [split (crosses_measurable f c k)]
    linarith only [ih (Fin.snoc s false), ih (Fin.snoc s true), sup s]

private theorem lower_ae (U : ℕ → Set Cantor) (hm : ∀ i, MeasurableSet (U i))
    (f : ∀ {m : ℕ}, (Fin m → Bool) → ℝ)
    (h1 : ∀ {m : ℕ} (s : Fin m → Bool), f s ≤ 1)
    (lower : ∀ i {m : ℕ} (s : Fin m → Bool), probability (U i) s ≤ f s) :
    ∀ᵐ x ∂fairHaar, x ∈ ⋃ i, U i → Tendsto (fun k => f (cantorPrefix k x)) atTop (𝓝 1) := by
  have density : ∀ᵐ x ∂fairHaar, ∀ i, Tendsto
      (fun k => cantorPrefixObservations.density fairHaar (U i) k x) atTop
      (𝓝 ((U i).indicator (1 : Cantor → ℝ) x)) :=
    ae_all_iff.mpr (fun i => haar_dyadic_density_ae _ (hm i))
  filter_upwards [density] with x h
  intro hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have lim := h i
  rw [Set.indicator_of_mem hi, Pi.one_apply] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds ?_ (fun _ => h1 _)
  intro k
  exact (prefix_probability (U i) k x).symm.le.trans (lower i _)

theorem dominate (U : ℕ → Set Cantor) (hm : ∀ i, MeasurableSet (U i))
    (f : ∀ {n : ℕ}, (Fin n → Bool) → ℝ)
    (h0 : ∀ {n : ℕ} (s : Fin n → Bool), 0 ≤ f s)
    (h1 : ∀ {n : ℕ} (s : Fin n → Bool), f s ≤ 1)
    (lower : ∀ i {n : ℕ} (s : Fin n → Bool), probability (U i) s ≤ f s)
    (sup : ∀ {n : ℕ} (s : Fin n → Bool),
      (f (Fin.snoc s false) + f (Fin.snoc s true)) / 2 ≤ f s)
    {n : ℕ} (s : Fin n → Bool) : probability (⋃ i, U i) s ≤ f s := by
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  by_cases h : a ≤ 0
  · exact h.trans (h0 s)
  have hp := (lt_of_not_ge h).trans ha
  let c := a / probability (⋃ i, U i) s
  have hc : 0 ≤ c := div_nonneg (lt_of_not_ge h).le hp.le
  have hc1 : c < 1 := (div_lt_one hp).mpr ha
  let L (m : ℕ) := {x | x ∈ cell s ∧ ∀ k ≥ m, x ∈ crosses f c k}
  have mono : Monotone L := fun _ _ hmn _ hx => ⟨hx.1, fun k hk => hx.2 k (hmn.trans hk)⟩
  have contained : cell s ∩ (⋃ i, U i) ≤ᵐ[fairHaar] ⋃ m, L m := by
    filter_upwards [lower_ae U hm f h1 lower] with x hx
    intro he
    obtain ⟨m, hs⟩ := eventually_atTop.mp ((hx he.2).eventually (lt_mem_nhds hc1))
    exact Set.mem_iUnion.mpr ⟨m, he.1, fun k hk => (hs k hk).le⟩
  have lim : Tendsto (fun m => fairHaar.real (L m)) atTop (𝓝 (fairHaar.real (⋃ m, L m))) :=
    (ENNReal.tendsto_toReal (measure_ne_top fairHaar _)).comp
      (tendsto_measure_iUnion_atTop (μ := fairHaar) mono)
  calc
    a = c * probability (⋃ i, U i) s := (div_mul_cancel₀ a hp.ne').symm
    _ ≤ c * (fairHaar.real (⋃ m, L m) / fairHaar.real (cell s)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (ENNReal.toReal_mono (measure_ne_top fairHaar _) (measure_mono_ae contained))
        measureReal_nonneg) hc
    _ ≤ f s := by
      apply le_of_tendsto ((lim.div_const (fairHaar.real (cell s))).const_mul c)
      filter_upwards [eventually_ge_atTop n] with k hk
      have sub : L k ⊆ cell s ∩ crosses f c k := fun _ hx => ⟨hx.1, hx.2 k le_rfl⟩
      exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (measureReal_mono sub) measureReal_nonneg) hc) (level_bound f h0 sup hc k s hk)

end IU1082.Conventional.Mass
