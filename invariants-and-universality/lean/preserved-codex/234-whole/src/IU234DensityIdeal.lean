import IU234ResidueCount

/-! The actual density ideal and its direct obstruction to proper additive
third-level extensions. This argument never passes through an Fσ ideal. -/
open Set Filter Topology Function
open InvariantsUniversality.PrimeExtension InvariantsUniversality.Resampling
open scoped Classical
noncomputable section
namespace IU234.Direct

def freq (A : Set ℕ) (n : ℕ) : ℝ := (cut A n).card / (n : ℝ)

theorem freq_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ freq A n := by
  unfold freq
  positivity

theorem finite_zero {A : Set ℕ} (h : A.Finite) : densityZero A := by
  have lim : Tendsto (fun n : ℕ => (h.toFinset.card:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  change Tendsto (freq A) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (freq_nonneg A) ?_
  intro n
  have b : cut A n ⊆ h.toFinset :=
    fun _ hi => h.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card b)) (by positivity)

theorem sub_zero {A B : Set ℕ} (h : A ⊆ B) (hb : densityZero B) : densityZero A := by
  change Tendsto (freq B) atTop (𝓝 0) at hb
  change Tendsto (freq A) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (freq_nonneg A) ?_
  intro n
  have b : cut A n ⊆ cut B n := by
    intro i hi
    obtain ⟨a,c⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨a,h c⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card b)) (by positivity)

theorem union_zero {A B : Set ℕ} (ha : densityZero A) (hb : densityZero B) :
    densityZero (A ∪ B) := by
  change Tendsto (freq A) atTop (𝓝 0) at ha
  change Tendsto (freq B) atTop (𝓝 0) at hb
  change Tendsto (freq (A ∪ B)) atTop (𝓝 0)
  have lim : Tendsto (fun n => freq A n + freq B n) atTop (𝓝 0) := by
    simpa only [zero_add] using ha.add hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (freq_nonneg _) ?_
  intro n
  have eq : cut (A ∪ B) n = cut A n ∪ cut B n := by
    ext i
    simp only [cut,Finset.mem_filter,Finset.mem_union,mem_union,and_or_left]
  change freq (A ∪ B) n ≤ freq A n + freq B n
  unfold freq
  rw [← add_div,eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le _ _) (by positivity)

def ideal : BitIdeal ℕ where
  sets := {A | densityZero A}
  empty_mem := finite_zero finite_empty
  mono_mem := sub_zero
  union_mem := union_zero

theorem ideal_fin : ideal.ContainsFinite := fun _ h => finite_zero h

theorem ideal_proper : ideal.Proper := by
  intro h
  change Tendsto (freq univ) atTop (𝓝 0) at h
  have lim : Tendsto (freq univ) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have eq : cut univ n = Finset.range n := by ext i; simp [cut]
    simp [freq,eq,hn.ne']
  exact zero_ne_one (tendsto_nhds_unique h lim)

/-- The diagonal point belongs to the original ideal and to none of
the Gδ pieces coding the alleged extension. -/
theorem no_extension (I : BitIdeal ℕ) (mem : ∀ A, A ∈ I.sets ↔ densityZero A) :
    NoProperExtension I .sigma 3 := by
  rintro ⟨K,inc,rk,proper⟩
  have fin : K.ContainsFinite := fun A ha => inc ((mem A).mpr (finite_zero ha))
  obtain ⟨G,g,eq⟩ := sigmaThree rk
  have sub (k : ℕ) : G k ⊆ K.codes := (iUnion_subset_iff.mp eq.symm.subset) k
  let b := build (show K.Borel from rk.measurableSet) fin proper g sub
  have inside : b.point ∈ K.codes := inc ((mem _).mpr (support_density b))
  rw [eq,mem_iUnion] at inside
  obtain ⟨k,hk⟩ := inside
  exact b.misses k hk

def inputs : Placement.IdealInputs where
  I := ideal
  membership := fun _ => Iff.rfl
  finite := ideal_fin
  noExtension := no_extension ideal (fun _ => Iff.rfl)

end IU234.Direct
