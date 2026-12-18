module

public import Paper3.Labels
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3.Labels
variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

theorem rest_support (a : ι) (s : ℝ) :
    ∀ᵐ u ∂Latest.rest s a, ∀ j, Function.update u a s j ≤ s := by
  apply ae_all_iff.mpr
  intro j
  by_cases hj : j = a
  · subst j; simp
  simp only [Function.update_of_ne hj]
  have h : ∀ᵐ v ∂Latest.hole s a j, v ≤ s := by
    rw [Latest.hole,if_neg hj,Latest.timeLaw]
    exact (ae_restrict_mem measurableSet_Icc).mono fun _ h => h.2
  exact (Measure.quasiMeasurePreserving_eval (Latest.hole s a) j).ae h

theorem work_split (V : Spin n → ℝ) (c : ι → Fin n) (y : Spin n)
    (a : ι) (u : ι → ℝ) {L s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) L)
    (hu : ∀ j, Function.update u a s j ≤ s) :
    work V c y L (Function.update u a s) =
      (L-s)*V (finalSpin c y) + work V (fewer a c) y s (omitOne a u) := by
  let w := Function.update u a s
  let f := fun t => V (atTime c y w t)
  have hm : Measurable f := (measurable_of_countable V).comp
    ((at_meas c y).comp (f:=fun t : ℝ => (w,t)) (measurable_const.prodMk measurable_id))
  have hi (l r : ℝ) : IntegrableOn f (Set.Icc l r) :=
    Integrable.of_bound (f:=f) hm.aestronglyMeasurable ‖V‖
      (ae_of_all _ fun t => norm_le_pi_norm V (atTime c y w t))
  have he : Set.Icc (0:ℝ) L = Set.Ico 0 s ∪ Set.Icc s L := by
    ext t; simp only [Set.mem_Icc,Set.mem_Ico,Set.mem_union]
    constructor
    · intro h; exact (lt_or_ge t s).imp (fun ht => ⟨h.1,ht⟩) (fun ht => ⟨ht,h.2⟩)
    · rintro (h|h)
      · exact ⟨h.1,h.2.le.trans hs.2⟩
      · exact ⟨hs.1.trans h.1,h.2⟩
  have hd : Disjoint (Set.Ico (0:ℝ) s) (Set.Icc s L) :=
    Set.disjoint_left.mpr fun _ h h' => h.2.not_ge h'.1
  change (∫ t in Set.Icc (0:ℝ) L, f t) = _
  rw [he,setIntegral_union hd measurableSet_Icc ((hi 0 s).mono_set Set.Ico_subset_Icc_self)
    (hi s L),add_comm]
  congr 1
  · have hr : (∫ t in Set.Icc s L, f t) = ∫ _t in Set.Icc s L, V (finalSpin c y) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact congrArg V (at_end c y w t fun j => (hu j).trans ht.1)
    rw [hr,setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hs.2),smul_eq_mul]
  · unfold work
    rw [integral_Icc_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ico
    intro t ht
    exact congrArg V (before_last c y a u ht.2)

def reward (V : Spin n → ℝ) (c : ι → Fin n) (y : Spin n) (L : ℝ) :=
  ∫ u, Real.exp (work V c y L u) ∂Latest.rect ι L

theorem last_reward [Nonempty ι] (V : Spin n → ℝ) (c : ι → Fin n) (y : Spin n)
    {L : ℝ} (hL : 0 ≤ L) :
    reward V c y L = ∑ a, ∫ s in (0:ℝ)..L,
      Real.exp ((L-s)*V (finalSpin c y)) * reward V (fewer a c) y s := by
  unfold reward
  rw [Latest.cube_last hL _ (work_meas V c y L).exp (work_exp_int V c y hL)]
  apply sum_congr rfl
  intro a _
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le hL] at hs
  dsimp only
  rw [← omit_law a,integral_map (omit_meas a).aemeasurable
    (work_meas V (fewer a c) y s).exp.aestronglyMeasurable,← integral_const_mul]
  apply integral_congr_ae
  apply (rest_support a s).mono
  intro u hu
  dsimp only
  rw [work_split V c y a u hs hu,Real.exp_add]

def endpoint (V : Spin n → ℝ) (c : ι → Fin n) (y x : Spin n) (L : ℝ) :=
  if finalSpin c y = x then reward V c y L else 0

theorem endpoint_step [Nonempty ι] (V : Spin n → ℝ) (c : ι → Fin n) (y x : Spin n)
    {L : ℝ} (hL : 0 ≤ L) :
    endpoint V c y x L = ∑ a, ∫ s in (0:ℝ)..L,
      Real.exp ((L-s)*V x) * endpoint V (fewer a c) y (flip (c a) x) s := by
  have h (a : ι) : finalSpin (fewer a c) y = flip (c a) x ↔ finalSpin c y = x := by
    rw [final_remove c y a]
    exact (flip_flip (c a)).eq_iff.symm
  unfold endpoint
  by_cases he : finalSpin c y = x
  · simp only [h,he,if_true]
    rw [last_reward V c y hL,he]
  · simp [h,he]
end Paper3.Labels
