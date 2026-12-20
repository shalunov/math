module
public import SKColdActualIterateMaps

@[expose] public section
noncomputable section
open Filter Topology Set Marked
open scoped Classical
namespace SKCold

/-- Exactly one full physical β-circle, on r=m+1 cells and r+1 endpoints.
The terminal endpoint is represented separately until imposing the original
closing event. -/
def circleCellStep (β : ℝ) (m : ℕ) : ℝ := β/((m:ℝ)+1)

def circleCellSite (β : ℝ) (m : ℕ) (i : Fin (m+2)) : ℝ :=
  -β/2+circleCellStep β m*(i.val:ℝ)

def circleCellIndex (β : ℝ) (m : ℕ) (t : ℝ) : Fin (m+2) :=
  ⟨min (m+1) ⌈(t+β/2)/circleCellStep β m⌉₊,Nat.lt_succ_of_le (min_le_left _ _)⟩

def circleDropTerminal (m : ℕ) (i : Fin (m+2)) : Fin (m+1) :=
  if h : i.val<m+1 then ⟨i.val,h⟩ else 0

theorem circleCellStep_pos {β : ℝ} (hβ : 0<β) (m : ℕ) :
    0<circleCellStep β m := div_pos hβ (by positivity)

theorem circleCellStep_tendsto (β : ℝ) :
    Tendsto (circleCellStep β) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
      (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := h.inv_tendsto_atTop
  change Tendsto (fun m : ℕ => β/((m:ℝ)+1)) atTop (𝓝 0)
  simp only [div_eq_mul_inv]
  simpa only [mul_zero] using hi.const_mul β

theorem circleCellIndex_meas (β : ℝ) (m : ℕ) : Measurable (circleCellIndex β m) := by
  let cl := fun n : ℕ =>
    (⟨min (m+1) n,Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (m+2))
  exact (Measurable.of_discrete (f := cl)).comp
    (Nat.measurable_ceil.comp ((measurable_id.add_const (β/2)).div_const (circleCellStep β m)))

theorem circleCellSite_endpoints (β : ℝ) (m : ℕ) :
    circleCellSite β m 0 = -β/2 ∧ circleCellSite β m (Fin.last (m+1))=β/2 := by
  constructor
  · simp [circleCellSite]
  · simp only [circleCellSite,circleCellStep,Fin.val_last,Nat.cast_succ]
    field_simp
    ring

/-- On the whole physical period, right sampling moves a time by less than
one physical mesh interval, even at the duplicate terminal site. -/
theorem circleCellSample_bracket {β : ℝ} (hβ : 0<β) (m : ℕ) {t : ℝ}
    (ht : t∈Icc (-β/2) (β/2)) :
    t≤circleCellSite β m (circleCellIndex β m t) ∧
      circleCellSite β m (circleCellIndex β m t)<t+circleCellStep β m := by
  let h := circleCellStep β m
  let q := (t+β/2)/h
  have hp : 0<h := circleCellStep_pos hβ m
  have he : h*((m:ℝ)+1)=β := by unfold h circleCellStep; field_simp
  have heq : h*q=t+β/2 := by unfold q; field_simp
  have hq₀ : 0≤q := div_nonneg (by linarith [ht.1]) hp.le
  have hq₁ : q≤((m+1:ℕ):ℝ) := by
    apply (div_le_iff₀ hp).mpr
    rw [Nat.cast_succ,mul_comm,he]
    linarith [ht.2]
  have hceil : ⌈q⌉₊≤m+1 := Nat.ceil_le.mpr hq₁
  have hi : (circleCellIndex β m t).val=⌈q⌉₊ := min_eq_right hceil
  unfold circleCellSite
  rw [hi]
  have hl := mul_le_mul_of_nonneg_left (Nat.le_ceil q) hp.le
  have hu := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one_of_gt_neg_one
    ((by norm_num : (-1:ℝ)<0).trans_le hq₀)) hp
  change t≤ -β/2+h*(⌈q⌉₊:ℝ) ∧ -β/2+h*(⌈q⌉₊:ℝ)<t+h
  rw [mul_add,mul_one,heq] at hu
  rw [heq] at hl
  constructor <;> linarith

theorem circleCellSample_eq_eventually {β : ℝ} (hβ : 0<β)
    (y : PathP) {s : ℝ} (hs : s∈Icc (-β/2) (β/2)) :
    ∀ᶠ m in atTop, signP y (circleCellSite β m (circleCellIndex β m s))=signP y s := by
  have ht : Tendsto (fun m => circleCellSite β m (circleCellIndex β m s)) atTop (𝓝 s) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using (circleCellStep_tendsto β).const_add s)
    · exact Eventually.of_forall fun m => (circleCellSample_bracket hβ m hs).1
    · exact Eventually.of_forall fun m => (circleCellSample_bracket hβ m hs).2.le
  exact (bitRight y ht (Eventually.of_forall fun m => (circleCellSample_bracket hβ m hs).1)).mono
    (fun _ e => congrArg sg e)

/-- A fixed proper interior window has no terminal-cell alias for all
finer physical circles. The result is uniform over the whole smaller
window, not merely over each fixed lag. -/
theorem circleCellInterior_not_terminal {β T : ℝ} (hβ : 0<β) (hT : T<β/2) :
    ∀ᶠ m in atTop, ∀ t∈Icc (-T) T, (circleCellIndex β m t).val<m+1 := by
  have he : ∀ᶠ m in atTop,circleCellStep β m<β/2-T :=
    circleCellStep_tendsto β (gt_mem_nhds (by linarith))
  filter_upwards [he] with m hm t ht
  have hbox : t∈Icc (-β/2) (β/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hu := (circleCellSample_bracket hβ m hbox).2
  by_contra! hn
  have hm' : (circleCellIndex β m t).val=m+1 := le_antisymm
    (Nat.le_of_lt_succ (circleCellIndex β m t).isLt) hn
  have hi : circleCellIndex β m t=Fin.last (m+1) := Fin.ext hm'
  rw [hi,(circleCellSite_endpoints β m).2] at hu
  linarith [ht.2]

end SKCold
end
#print axioms SKCold.circleCellSample_bracket
#print axioms SKCold.circleCellSample_eq_eventually
#print axioms SKCold.circleCellInterior_not_terminal
