module
public import StrictTropCurve14

@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {W : Set (Point n)}

theorem wt_smul (a : Row n) (t : ℝ) (z : Fin n → ℝ) : wt a (t • z) = t * wt a z := by
  simp only [wt,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem trop_smul {w : Fin n → ℝ} (hw : w ∈ Trop W) {t : ℝ} (ht : 0 ≤ t) :
    t • w ∈ Trop W := by
  intro m a ha c hc eq i
  obtain ⟨j,hj,hh⟩ := hw m a ha c hc eq i
  exact ⟨j,hj,by simpa only [wt_smul] using mul_le_mul_of_nonneg_left hh ht⟩

private theorem finite_local (B : Finset ℚ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, (∃ a ∈ B, y = (a:ℝ)) → y = x := by
  let T := (fun a : ℚ => (a : ℝ)) '' (B : Set ℚ)
  have h : (T \ {x}).Finite := (B.finite_toSet.image _).sdiff
  have he := h.isClosed.isOpen_compl.mem_nhds (x := x) (by simp)
  filter_upwards [he] with y hy
  rintro ⟨a,ha,rfl⟩
  by_contra hn
  exact hy ⟨⟨a,ha,rfl⟩,hn⟩

theorem slope_local {w : Fin n → ℝ} (i : Fin n) (hi : w i ≠ 0)
    (hc : ClosedG W) (hd : ¬ AtLeast W Prod.snd 2) :
    ∀ᶠ z in 𝓝 w, z ∈ Trop W → ∀ j, z j / z i = w j / w i := by
  have one (j : Fin n) : ∀ᶠ z in 𝓝 w, z ∈ Trop W → z j / z i = w j / w i := by
    have nz := (continuous_apply i).continuousAt.eventually_ne hi
    by_cases eq : i = j
    · subst j
      filter_upwards [nz] with z hz _
      simp [hz,hi]
    obtain ⟨B,hB⟩ := curve_slopes hc hd eq
    have ct : ContinuousAt (fun z : Fin n → ℝ => z j / z i) w :=
      (continuous_apply j).continuousAt.div (continuous_apply i).continuousAt hi
    filter_upwards [ct.tendsto.eventually (finite_local B (w j / w i)),nz] with z hz hn ht
    obtain ⟨a,ha,he⟩ := hB z ht hn
    exact hz ⟨a,ha,(div_eq_iff hn).mpr he⟩
  filter_upwards [Filter.eventually_all.mpr one] with z hz ht j
  exact hz j ht

/-- At each nonzero weight of a toric curve its tropicalization agrees
locally with the full real line through that weight. No smoothness, fan,
or fundamental-theorem-of-tropical-geometry oracle enters the proof. -/
theorem curve_line_germ (hc : ClosedG W) (hd : ¬ AtLeast W Prod.snd 2)
    {w : Fin n → ℝ} (hw : w ∈ Trop W) (hne : w ≠ 0) :
    ∀ᶠ z in 𝓝 w, z ∈ Trop W ↔ ∃ t : ℝ, z = t • w := by
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have ct : ContinuousAt (fun z : Fin n → ℝ => z i / w i) w := (continuous_apply i).continuousAt.div_const _
  have hpos : ∀ᶠ z : Fin n → ℝ in 𝓝 w, 0 < z i / w i :=
    ct.tendsto.eventually (Ioi_mem_nhds (by simp [hi]))
  filter_upwards [slope_local i hi hc hd,hpos] with z hz hzi
  have nz : z i ≠ 0 := fun e => by simpa [e] using hzi
  constructor
  · intro ht
    refine ⟨z i / w i,?_⟩
    funext j
    have h' := (div_eq_div_iff nz hi).mp (hz ht j)
    change z j = z i / w i * w j
    field_simp
    linarith
  · rintro ⟨t,rfl⟩
    have e : 0 < t := by simpa [Pi.smul_apply,smul_eq_mul,hi] using hzi
    exact trop_smul hw e.le

private def normal (i : Fin 3) (q : Fin 2 → ℚ) : Rows 2 3 :=
  fun j l => (if i.succAbove j = l then ((q j).den:ℤ) else 0) -
    (if i = l then (q j).num else 0)

private theorem pick {K : Type} [Field K] (j : Fin n) (c : ℤ) (z : Fin n → K) :
    (∑ l, ((if j = l then c else 0 : ℤ) : K) * z l) = (c:K) * z j := by
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private theorem normal_lin (i : Fin 3) (q : Fin 2 → ℚ) (z : Vec 3) (j : Fin 2) :
    lin (normal i q j) z = ((q j).den:ℂ) * z (i.succAbove j) - ((q j).num:ℂ) * z i := by
  classical
  simp only [lin,normal,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,pick,Int.cast_natCast]

private theorem normal_wt (i : Fin 3) (q : Fin 2 → ℚ) (z : Fin 3 → ℝ) (j : Fin 2) :
    wt (normal i q j) z = ((q j).den:ℝ) * z (i.succAbove j) - ((q j).num:ℝ) * z i := by
  classical
  simp only [wt,normal,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,pick,Int.cast_natCast]

private theorem normal_indep (i : Fin 3) (q : Fin 2 → ℚ) : Indep (normal i q) := by
  intro y
  let z : Vec 3 := i.insertNth 0 (fun j => y j / (q j).den)
  refine ⟨z,funext fun j => ?_⟩
  change lin (normal i q j) z = _
  simp [normal_lin,z]
  field_simp

private theorem normal_zero (i : Fin 3) (q : Fin 2 → ℚ) (z : Fin 3 → ℝ) (j : Fin 2) :
    wt (normal i q j) z = 0 ↔ z (i.succAbove j) = (q j:ℝ) * z i := by
  rw [normal_wt,sub_eq_zero,Rat.cast_def]
  have h : ((q j).den:ℝ) ≠ 0 := by exact_mod_cast (q j).den_ne_zero
  constructor <;> intro he <;> field_simp at * <;> linarith

/-- In ambient dimension three, *every* nonzero weight of the actual
one-dimensional fibre is regular, with an explicit pair of full rank
integral normal rows and precisely the radial line as kernel. -/
theorem regular_curve_point {W : Set (Point 3)} (hc : ClosedG W)
    (hd : ¬ AtLeast W Prod.snd 2) {w : Fin 3 → ℝ} (hw : w ∈ Trop W) (hne : w ≠ 0) :
    ∃ A : Rows 2 3, Indep A ∧ w ∈ RegularFlat W A ∧
      ∀ z, (∀ j, wt (A j) z = 0) ↔ ∃ t : ℝ, z = t • w := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have ratio (j : Fin 2) : ∃ b : ℚ, w (i.succAbove j) = (b:ℝ) * w i := by
    obtain ⟨B,hB⟩ := curve_slopes hc hd (i.succAbove_ne j).symm
    obtain ⟨b,_,he⟩ := hB w hw hi
    exact ⟨b,he⟩
  choose q hq using ratio
  have kn (z : Fin 3 → ℝ) : (∀ j, wt (normal i q j) z = 0) ↔ ∃ t : ℝ, z = t • w := by
    constructor
    · intro he
      refine ⟨z i / w i,funext fun k => ?_⟩
      rcases i.eq_self_or_eq_succAbove k with rfl|⟨l,rfl⟩
      · simp [Pi.smul_apply,smul_eq_mul,hi]
      · rw [(normal_zero i q z l).mp (he l)]
        simp only [Pi.smul_apply,smul_eq_mul,hq]
        field_simp
    · rintro ⟨t,rfl⟩ j
      apply (normal_zero i q _ j).mpr
      simp only [Pi.smul_apply,smul_eq_mul,hq]
      ring
  refine ⟨normal i q,normal_indep i q,⟨hw,?_⟩,kn⟩
  filter_upwards [curve_line_germ hc hd hw hne] with z hz
  exact hz.trans (kn z).symm

end EAC.ResultI.StrictCone
end
