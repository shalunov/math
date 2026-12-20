module
public import SKRCut

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

theorem pin_perm {l r : List ℝ} (e : l.Perm r) : pinWord l = pinWord r := by
  funext p
  exact (e.map _).prod_eq

theorem free_word_shift (hg : 0 ≤ Γ) (ha : a ∈ Set.Icc 0 β)
    (l : List ℝ) (i : ∀ t ∈ l, t ∈ Set.Icc 0 β) :
    (∫ p, pinWord l p ∂freeLoops 1 Γ β) =
    ∫ p, pinWord (l.map (cutAt β a)) p ∂freeLoops 1 Γ β := by
  let z := l.mergeSort (fun x y => decide (x ≤ y))
  have s : z.Pairwise (· ≤ ·) := List.sortedLE_mergeSort.pairwise
  let c := fun t => decide (t ≤ a)
  have h : (z.filter c ++ z.filter (fun t => !c t)).Perm l :=
    (List.filter_append_perm c z).trans (List.mergeSort_perm ..)
  have j : ∀ t ∈ z, t ∈ Set.Icc 0 β := fun x hx =>
    i x ((List.mergeSort_perm ..).mem_iff.mp hx)
  rw [← pin_perm h,← pin_perm (h.map (cutAt β a))]
  apply pin_cut_trace hg ha _ _ (s.filter _) (s.filter _)
  · intro t ht
    obtain ⟨k,b⟩ := List.mem_filter.mp ht
    exact ⟨(j t k).1,of_decide_eq_true b⟩
  · intro t ht
    obtain ⟨k,b⟩ := List.mem_filter.mp ht
    exact ⟨by simpa [c] using b,(j t k).2⟩

theorem spin_col_tame (t : ℝ) : Tame (fun p : History 1 => spin p 0 t) :=
  ⟨(spin_joint 1 0).comp (measurable_id.prodMk measurable_const),1,fun _ => (abs_spin ..).le⟩

theorem pin_tame (l : List ℝ) : Tame (pinWord l) := by
  induction l with
  | nil => exact tame_const 1
  | cons t l ih => exact tame_mul (spin_col_tame t) ih

theorem pin_word_abs (l : List ℝ) (p : History 1) : |pinWord l p| = 1 := by
  induction l with
  | nil => simp [pinWord]
  | cons t l ih =>
    change |spin p 0 t * pinWord l p| = _
    rw [abs_mul,abs_spin,ih,one_mul]

theorem cut_meas (a : ℝ) : Measurable (cutAt 1 a) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_id.add measurable_const) (measurable_id.add measurable_const)

theorem cut_scale (hb : 0 < β) (a u : ℝ) :
    cutAt β (β*a) (β*u) = β * cutAt 1 a u := by
  unfold cutAt
  simp only [mul_le_mul_iff_right₀ hb]
  split <;> ring

theorem cut_profile (hg : 0 ≤ Γ) (j : GridGood Γ hb w)
    (_ha : a ∈ Set.Icc 0 β) (hs : s ∈ Set.Icc 0 β) (ht : t ∈ Set.Icc 0 β) :
    profile Γ hb w |cutAt β a s - cutAt β a t| = profile Γ hb w |s-t| := by
  unfold cutAt
  split <;> split
  · rw [add_sub_add_right_eq_sub]
  · rw [abs_of_nonneg (by linarith [hs.1,ht.2] : 0 ≤ s+(β-a)-(t+ -a)),
        abs_sub_comm s t,abs_of_nonneg (by linarith : 0 ≤ t-s),
        show s+(β-a)-(t+ -a)=β-(t-s) by ring]
    exact profile_symm hg j ⟨by linarith,by linarith [hs.1,ht.2]⟩
  · rw [abs_sub_comm,abs_of_nonneg (by linarith [ht.1,hs.2] : 0 ≤ t+(β-a)-(s+ -a)),
        abs_of_nonneg (by linarith : 0 ≤ s-t),
        show t+(β-a)-(s+ -a)=β-(s-t) by ring]
    exact profile_symm hg j ⟨by linarith,by linarith [ht.1,hs.2]⟩
  · rw [add_sub_add_right_eq_sub]

-- REPORTS
end SK
end
end
#check SK.pin_perm
#print axioms SK.pin_perm
#check SK.free_word_shift
#print axioms SK.free_word_shift
#check SK.spin_col_tame
#print axioms SK.spin_col_tame
#check SK.pin_tame
#print axioms SK.pin_tame
#check SK.pin_word_abs
#print axioms SK.pin_word_abs
#check SK.cut_meas
#print axioms SK.cut_meas
#check SK.cut_scale
#print axioms SK.cut_scale
#check SK.cut_profile
#print axioms SK.cut_profile
