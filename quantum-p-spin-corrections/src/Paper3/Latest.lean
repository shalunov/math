module

public import Paper3.Triangle
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3
namespace Latest
variable {ι : Type} [Fintype ι] [LinearOrder ι]
def timeLaw (L : ℝ) := volume.restrict (Set.Icc (0:ℝ) L)
instance time_finite (L : ℝ) : IsFiniteMeasure (timeLaw L) := by unfold timeLaw; infer_instance
def rect (ι : Type) [Fintype ι] (L : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ => timeLaw L
def hole (L : ℝ) (i j : ι) : Measure ℝ := if j=i then Measure.dirac 0 else timeLaw L
instance hole_finite (L : ℝ) (i j : ι) : IsFiniteMeasure (hole L i j) := by
  unfold hole; split <;> infer_instance
def rest (L : ℝ) (i : ι) : Measure (ι → ℝ) := Measure.pi (hole L i)
instance rest_finite (L : ℝ) (i : ι) : IsFiniteMeasure (rest L i) := by
  unfold rest; infer_instance

def fill (i : ι) (z : ℝ × (ι → ℝ)) := Function.update z.2 i z.1
omit [Fintype ι] in
theorem fill_meas (i : ι) : Measurable (fill i) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j=i
  · subst j; simp only [fill,Function.update_self]; exact measurable_fst
  · simp only [fill,Function.update_of_ne h]; exact measurable_snd.eval

theorem fill_law (L : ℝ) (i : ι) :
    ((timeLaw L).prod (rest L i)).map (fill i) = rect ι L := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (fill_meas i) (MeasurableSet.univ_pi hs)]
  let B : ι → Set ℝ := fun j => if j=i then Set.univ else s j
  have hpre : fill i ⁻¹' (Set.univ.pi s) = s i ×ˢ (Set.univ.pi B) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod,fill]
    constructor
    · intro h
      refine ⟨by simpa using h i,fun j => ?_⟩
      by_cases he : j=i
      · simp [B,he]
      · simpa [B,he] using h j
    · rintro ⟨hx,hy⟩ j
      by_cases he : j=i
      · subst j; simpa using hx
      · simpa [B,he] using hy j
  rw [hpre,Measure.prod_prod,rest,Measure.pi_pi]
  rw [← mul_prod_erase univ (fun j => hole L i j (B j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => timeLaw L (s j)) (mem_univ i)]
  have h0 : hole L i i (B i) = 1 := by simp [hole,B]
  rw [h0,one_mul]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [hole,B,(mem_erase.mp hj).1]

/-- Earliest index among the latest jump times. -/
def cone (i : ι) := {u : ι → ℝ | ∀ j, if j < i then u j < u i else u j ≤ u i}
theorem cone_meas (i : ι) : MeasurableSet (cone i) := by
  unfold cone; rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  by_cases hj : j < i
  · simp only [if_pos hj]; exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  · simp only [if_neg hj]; exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)

omit [Fintype ι] in
theorem cones_disjoint : Pairwise (Function.onFun Disjoint (@cone ι _)) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro u hi hj
  unfold cone at hi hj
  have h₁ := hi j
  have h₂ := hj i
  rcases lt_or_gt_of_ne hne with h|h
  · rw [if_neg (not_lt.mpr h.le)] at h₁
    rw [if_pos h] at h₂
    exact h₂.not_ge h₁
  · rw [if_pos h] at h₁
    rw [if_neg (not_lt.mpr h.le)] at h₂
    exact h₁.not_ge h₂

theorem cones_cover [Nonempty ι] : ⋃ i : ι, cone i = Set.univ := by
  ext u
  constructor
  · intro _; trivial
  intro _
  obtain ⟨m,_,hm⟩ := exists_max_image univ u univ_nonempty
  let A := univ.filter fun j => u j = u m
  have hA : A.Nonempty := ⟨m,by simp [A]⟩
  refine Set.mem_iUnion.mpr ⟨A.min' hA,?_⟩
  have ha : u (A.min' hA) = u m := (mem_filter.mp (min'_mem A hA)).2
  intro j
  rw [ha]
  split
  next hj =>
    apply lt_of_le_of_ne (hm j (mem_univ j))
    intro he
    exact hj.not_ge (min'_le _ j (mem_filter.mpr ⟨mem_univ j,he⟩))
  next => exact hm j (mem_univ j)

def side (i : ι) (s : ℝ) (j : ι) : Set ℝ :=
  if j=i then Set.univ else if j < i then Set.Iio s else Set.Iic s

omit [Fintype ι] in
theorem slice (i : ι) (s : ℝ) :
    {u : ι → ℝ | fill i (s,u) ∈ cone i} = Set.univ.pi (side i s) := by
  ext u
  simp only [Set.mem_ofPred_eq,Set.mem_univ_pi,cone,fill,Function.update_self]
  apply forall_congr'
  intro j
  by_cases hj : j=i
  · simp [side,hj]
  · by_cases h : j < i <;> simp [side,h,hj]

theorem slice_law (i : ι) {L s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) L) :
    (rest L i).restrict (Set.univ.pi (side i s)) = rest s i := by
  unfold rest
  rw [Measure.restrict_pi_pi]
  congr 1
  funext j
  unfold hole side
  by_cases he : j=i
  · simp [he]
  simp only [if_neg he,timeLaw]
  by_cases hj : j < i
  · have eq : Set.Iio s ∩ Set.Icc (0:ℝ) L = Set.Ico 0 s := by
      ext r; exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans hs.2⟩⟩
    rw [if_pos hj,Measure.restrict_restrict measurableSet_Iio,eq]
    exact Measure.restrict_congr_set Ico_ae_eq_Icc
  · have eq : Set.Iic s ∩ Set.Icc (0:ℝ) L = Set.Icc 0 s := by
      ext r; exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hs.2⟩⟩
    rw [if_neg hj,Measure.restrict_restrict measurableSet_Iic,eq]

theorem integrate_last (i : ι) {L : ℝ} (hL : 0 ≤ L) (f : (ι → ℝ) → ℝ)
    (hm : Measurable f) (hi : Integrable f (rect ι L)) :
    (∫ u in cone i, f u ∂rect ι L) =
      ∫ s in (0:ℝ)..L, ∫ u, f (Function.update u i s) ∂rest s i := by
  let μ := (timeLaw L).prod (rest L i)
  have ha := (hm.indicator (cone_meas i)).stronglyMeasurable
  have hfi : Integrable ((cone i).indicator f ∘ fill i) μ := by
    rw [← integrable_map_measure ha.aestronglyMeasurable (fill_meas i).aemeasurable]
    unfold μ; rw [fill_law]; exact hi.indicator (cone_meas i)
  rw [← integral_indicator (cone_meas i), ← fill_law L i,
    integral_map (fill_meas i).aemeasurable ha.aestronglyMeasurable,
    intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
  refine (integral_prod _ hfi).trans ?_
  apply integral_congr_ae
  apply (ae_restrict_mem measurableSet_Icc).mono
  intro s hs
  have e : (fun u => ((cone i).indicator f ∘ fill i) (s,u)) =
      (Set.univ.pi (side i s)).indicator (fun u => f (Function.update u i s)) := by
    rw [← slice]
    funext u; rfl
  have hm' : MeasurableSet (Set.univ.pi (side i s)) := by
    rw [← slice]
    exact ((fill_meas i).comp (measurable_const.prodMk measurable_id)) (cone_meas i)
  change (∫ u, ((cone i).indicator f ∘ fill i) (s,u) ∂rest L i) = _
  rw [e,integral_indicator hm',slice_law _ hs]

theorem cube_last [Nonempty ι] {L : ℝ} (hL : 0 ≤ L) (f : (ι → ℝ) → ℝ)
    (hm : Measurable f) (hi : Integrable f (rect ι L)) :
    (∫ u, f u ∂rect ι L) =
      ∑ i, ∫ s in (0:ℝ)..L, ∫ u, f (Function.update u i s) ∂rest s i := by
  have hh := integral_iUnion_fintype cone_meas cones_disjoint (fun _ => hi.integrableOn)
  rw [cones_cover,setIntegral_univ] at hh
  rw [hh]
  exact sum_congr rfl fun i _ => integrate_last i hL f hm hi
end Latest
end Paper3
