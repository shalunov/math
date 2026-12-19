module

public import Paper3.Shuffle
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3
variable {n p : ℕ}

def singleProfile (i : Fin n) : Profile n := fun j => if j = i then 1 else 0
theorem singleProfile_inj : Function.Injective (@singleProfile n) := by
  intro i j h
  by_contra hne
  have hi := congrFun h i
  simp [singleProfile,hne] at hi

theorem profiles_two (n : ℕ) : profiles n 2 = univ.image singleProfile := by
  ext q
  rw [mem_profiles,mem_image]
  constructor
  · intro h
    have hx : ∃ i, q i ≠ 0 := by
      by_contra! hz
      simp [hz] at h
    obtain ⟨i,hi⟩ := hx
    have he := sum_erase_add univ q (mem_univ i)
    have he0 : ∑ j ∈ univ.erase i, q j = 0 := by omega
    refine ⟨i,mem_univ _,?_⟩
    funext j
    by_cases hj : j = i
    · subst j; simp [singleProfile]; omega
    · have hj0 := (sum_eq_zero_iff_of_nonneg (fun k _ => Nat.zero_le (q k))).mp he0 j
        (mem_erase.mpr ⟨hj,mem_univ j⟩)
      simp [singleProfile,hj,hj0]
  · rintro ⟨i,_,rfl⟩
    simp [singleProfile]

theorem factor_two (i : Fin n) : symmetryFactor (singleProfile i) = 2 := by
  unfold symmetryFactor
  rw [prod_eq_single i]
  · simp [singleProfile]
  · intro j _ hj; simp [singleProfile,hj]
  · simp

def pairLoop (x : Spin n) (i : Fin n) (k : ℕ) (u : Fin (2*k) → ℝ) : Fin n → Loop :=
  fun j => if j = i then encode k (x i) u else (x j,0,fun _ => 0)

theorem pairLoop_meas (x : Spin n) (i : Fin n) (k : ℕ) :
    Measurable (pairLoop x i k) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j = i
  · simp only [pairLoop,if_pos hj]; exact encode_meas _ _
  · simp only [pairLoop,if_neg hj]; exact measurable_const

theorem single_box (g : Couplings n p) (x : Spin n) (i : Fin n) {L : ℝ} (hL : 0 ≤ L) :
    rewardBox L g x (singleProfile i) =
    ∫ u, Real.exp (action L g (pairLoop x i 1 u)) ∂cube L 1 := by
  let q := singleProfile i
  have hi : q i = 1 := by simp [q,singleProfile]
  have hz (j : Fin n) (hj : j ≠ i) : q j = 0 := by simp [q,singleProfile,hj]
  have hp (u : Locations q) : pack x q u = pairLoop x i (q i) (u i) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [pack,pairLoop]
    · simp [pack,pairLoop,hj,encode,hz j hj]
  have he : (boxes L q).map (Function.eval i) = cube L (q i) := by
    unfold boxes
    rw [Measure.pi_map_eval,prod_eq_one,one_smul]
    intro j hj
    rw [cube_mass hL,hz j (mem_erase.mp hj).1]; simp
  have hh := (measurable_action g L).exp.comp (pairLoop_meas x i (q i))
  unfold rewardBox
  change (∫ u : Locations q, Real.exp (action L g (pack x q u)) ∂boxes L q) = _
  simp_rw [hp]
  have hu := integral_map (μ:=boxes L q) (φ:=Function.eval i)
    (measurable_pi_apply i).aemeasurable hh.aestronglyMeasurable
  rw [he] at hu
  refine hu.symm.trans ?_
  change (∫ u, Real.exp (action L g (pairLoop x i (q i) u)) ∂cube L (q i)) = _
  rw [hi]

def excursion (g : Couplings n p) (x : Spin n) (i : Fin n) (L r s : ℝ) :=
  Real.exp (L*U g x + |s-r| *(U g (flip i x)-U g x))

theorem pair_state (x : Spin n) (i : Fin n) (u : Fin 2 → ℝ) (t : ℝ) :
    state (pairLoop x i 1 u) t =
      if t ∈ Set.Ico (min (u 0) (u 1)) (max (u 0) (u 1)) then flip i x else x := by
  funext j
  by_cases hj : j = i
  · subst j
    have h₀ : (⟨0,by decide⟩ : Fin 2) = 0 := rfl
    have h₁ : (⟨1,by decide⟩ : Fin 2) = 1 := rfl
    simp only [state,pairLoop,if_true,value,encode,show 2*1=(2:ℕ) by rfl,
      Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      dif_pos (by decide : 0 < 2),dif_pos (by decide : 1 < 2),h₀,h₁,
      Set.mem_Ico,min_le_iff,lt_max_iff,ite_apply,flip]
    by_cases h : u 0 ≤ t <;> by_cases k : u 1 ≤ t <;>
      simp [h,k,lt_iff_not_ge]
  · simp [state,pairLoop,hj,value,ite_apply,flip]

theorem pair_reward (g : Couplings n p) (x : Spin n) (i : Fin n) (L : ℝ) (u : Fin 2 → ℝ)
    (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) L) :
    Real.exp (action L g (pairLoop x i 1 u)) = excursion g x i L (u 0) (u 1) := by
  let D := Set.Ico (min (u 0) (u 1)) (max (u 0) (u 1))
  let d := U g (flip i x) - U g x
  have hd : MeasurableSet D := measurableSet_Ico
  have he (t : ℝ) : U g (state (pairLoop x i 1 u) t) =
      U g x + D.indicator (fun _ => d) t := by
    rw [pair_state]
    by_cases h : t ∈ D
    · rw [if_pos h,Set.indicator_of_mem h]; unfold d; ring
    · rw [if_neg h,Set.indicator_of_notMem h,add_zero]
  have hs : D ⊆ Set.Icc (0:ℝ) L := fun t ht =>
    ⟨(le_min (hu 0).1 (hu 1).1).trans ht.1,ht.2.le.trans (max_le (hu 0).2 (hu 1).2)⟩
  have hL := (hu 0).1.trans (hu 0).2
  have hl : max (u 0) (u 1) - min (u 0) (u 1) = |u 1 - u 0| := by
    rcases le_total (u 0) (u 1) with h|h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonneg (by linarith)]
    · rw [max_eq_left h,min_eq_right h,abs_of_nonpos (by linarith)];ring
  unfold action excursion
  simp_rw [he]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hd),
    integral_indicator hd,Measure.restrict_restrict_of_subset hs,setIntegral_const,setIntegral_const]
  simp [Measure.real,D,Real.volume_Icc,Real.volume_Ico,hl,hL,d]

theorem reward_two (g : Couplings n p) (x : Spin n) (i : Fin n) {L : ℝ} (hL : 0 ≤ L) :
    rewardBox L g x (singleProfile i) =
    ∫ u : Fin 2 → ℝ, excursion g x i L (u 0) (u 1) ∂cube L 1 := by
  rw [single_box _ _ _ hL]
  apply integral_congr_ae
  apply Filter.Eventually.mono _ (fun u hu => pair_reward g x i L u hu)
  rw [ae_all_iff]
  intro j
  exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin 2 =>
    volume.restrict (Set.Icc (0:ℝ) L)) (i:=j)).eventually (ae_restrict_mem measurableSet_Icc)
end Paper3
