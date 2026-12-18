module

public import PhysicalCell
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {ι : Type} [Fintype ι]

abbrev Pattern (ι : Type) := ι → Bool

def halfOpenWindow (L R : ℝ) (b : Bool) : Set ℝ :=
  if b then Set.Ico 0 L else Set.Icc L (L+R)

def closedWindow (L R : ℝ) (b : Bool) : Set ℝ :=
  if b then Set.Icc 0 L else Set.Icc L (L+R)

def patternBox (L R : ℝ) (b : Pattern ι) : Set (ι → ℝ) :=
  Set.univ.pi fun j => halfOpenWindow L R (b j)

def closedPatternBox (L R : ℝ) (b : Pattern ι) : Set (ι → ℝ) :=
  Set.univ.pi fun j => closedWindow L R (b j)

theorem halfOpenWindow_meas (L R : ℝ) (b : Bool) : MeasurableSet (halfOpenWindow L R b) := by
  cases b
  · exact measurableSet_Icc
  · exact measurableSet_Ico

theorem pattern_meas (L R : ℝ) (b : Pattern ι) : MeasurableSet (patternBox L R b) :=
  MeasurableSet.univ_pi fun i => halfOpenWindow_meas L R (b i)

theorem pattern_disjoint (L R : ℝ) : Pairwise (Function.onFun Disjoint (patternBox (ι:=ι) L R)) := by
  intro a b hab
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hab
  apply Set.disjoint_left.mpr
  intro u hua hub
  have ha := (Set.mem_univ_pi.mp hua) j
  have hb := (Set.mem_univ_pi.mp hub) j
  rcases ea : a j with _|_ <;> rcases eb : b j with _|_
  · exact hj (ea.trans eb.symm)
  · simp [halfOpenWindow,ea,eb] at ha hb
    linarith [ha.1,hb.2]
  · simp [halfOpenWindow,ea,eb] at ha hb
    linarith [ha.2,hb.1]
  · exact hj (ea.trans eb.symm)

theorem pattern_cover {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    (⋃ b : Pattern ι, patternBox L R b) = Set.univ.pi (fun _ : ι => Set.Icc 0 (L+R)) := by
  classical
  ext u
  rw [Set.mem_iUnion,Set.mem_univ_pi]
  constructor
  · rintro ⟨b,hb⟩ j
    have h := Set.mem_univ_pi.mp hb j
    cases hbj : b j <;> simp [halfOpenWindow,hbj] at h
    · exact ⟨hL.trans h.1,h.2⟩
    · exact ⟨h.1, by linarith [h.2]⟩
  · intro h
    refine ⟨fun j => decide (u j < L),Set.mem_univ_pi.mpr ?_⟩
    intro j
    by_cases hj : u j < L
    · simpa [halfOpenWindow,hj] using (show u j ∈ Set.Ico 0 L from ⟨(h j).1,hj⟩)
    · simpa [halfOpenWindow,hj] using (show u j ∈ Set.Icc L (L+R) from ⟨le_of_not_gt hj,(h j).2⟩)

theorem integral_by_pattern [DecidableEq ι] {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) {f : (ι → ℝ) → ℝ}
    (hf : Integrable f (Latest.rect ι (L+R))) :
    (∫ u, f u ∂Latest.rect ι (L+R)) =
      ∑ b : Pattern ι, ∫ u in patternBox L R b, f u ∂Latest.rect ι (L+R) := by
  rw [← integral_iUnion_fintype (pattern_meas L R) (pattern_disjoint L R) (fun b => hf.integrableOn),
    pattern_cover hL hR]
  have hh := (rect_support (ι:=ι) (L+R)).mono (fun u hu => Set.mem_univ_pi.mpr hu)
  rw [Measure.restrict_eq_self_of_ae_mem hh]

theorem no_cut_clock (T L : ℝ) : ∀ᵐ u ∂Latest.rect ι T, ∀ j, u j ≠ L := by
  apply ae_all_iff.mpr
  intro j
  haveI : NullSingletonClass (Latest.timeLaw T) := by unfold Latest.timeLaw; infer_instance
  exact Measure.ae_eval_ne (fun _ : ι => Latest.timeLaw T) j L

theorem closed_box_eq_ae (L R T : ℝ) (b : Pattern ι) :
    patternBox L R b =ᵐ[Latest.rect ι T] closedPatternBox L R b := by
  filter_upwards [no_cut_clock (ι:=ι) T L] with u hu
  change (u ∈ patternBox L R b) = (u ∈ closedPatternBox L R b)
  apply propext
  simp only [patternBox,closedPatternBox,Set.mem_univ_pi]
  apply forall_congr'
  intro j
  cases h : b j <;> simp [halfOpenWindow,closedWindow,h,lt_iff_le_and_ne,hu j]

theorem cut_factorial (k j : ℕ) :
    (((k+j).choose k):ℝ)/((k+j).factorial:ℝ) =
      ((k.factorial:ℝ)*(j.factorial:ℝ))⁻¹ := by
  have hk : (k.factorial:ℝ) ≠ 0 := by positivity
  have hj : (j.factorial:ℝ) ≠ 0 := by positivity
  have hkj : ((k+j).factorial:ℝ) ≠ 0 := by positivity
  field_simp
  exact_mod_cast (show (k+j).choose k*k.factorial*j.factorial = (k+j).factorial by
    simpa [Nat.add_sub_cancel_left] using Nat.choose_mul_factorial_mul_factorial
      (n:=k+j) (k:=k) (by omega))

/-- Number and exact symmetry weight of allocations of k labelled clocks to a left part. -/
theorem grouped_labels_weight (k j : ℕ) :
    (((Finset.univ : Finset (Fin (k+j))).powersetCard k).card:ℝ)/((k+j).factorial:ℝ) =
      ((k.factorial:ℝ)*(j.factorial:ℝ))⁻¹ := by
  rw [card_powersetCard,card_univ,Fintype.card_fin,cut_factorial]

#print axioms pattern_disjoint
#print axioms integral_by_pattern
#print axioms closed_box_eq_ae
#print axioms grouped_labels_weight
end Paper3.PhysicalGlue

