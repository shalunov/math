module
public import SKFInsertion

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


variable [IsProbabilityMeasure α] {i j φ : ℕ → ℕ} {η : ProbabilityMeasure ℝ}

theorem weak_upper (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (u : tracks i t) (v : tracks j t) (p : Tendsto φ atTop atTop)
    (m : Tendsto (fun k => forwardGrid hg hb X α (φ k) (j (φ k))) atTop (𝓝 η))
    (b : Tame F) {L : ℝ≥0} (l : LipschitzWith L F)
    (h : (∫ y, F y ∂η.toMeasure) < B) :
    ∀ᶠ k in atTop, (∫ y, F y ∂(forwardGrid hg hb X α k (i k)).toMeasure) < B := by
  have z := (moment_diff (tame_light η.toMeasure b) 0).continuousAt
  have w : freeMoment η.toMeasure F 0 < B := by simp [freeMoment,logDraw,h]
  obtain ⟨d,r,a⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (z.eventually (gt_mem_nhds w)))).exists
  change 0 < d at r
  obtain ⟨c,c₁,c₂⟩ := exists_between a
  have y : bend (fun x => d * F x) (d*L) := by
    intro x y
    have e := l.dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq] at e
    linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans e) r.le]
  filter_upwards [(weak_free m l.continuous b r.ne').eventually_lt_const c₁,
    prefixInsert_cross (α:=α) hg hb X (tame_mul (tame_const d) b) y u v p
      (mul_pos r (sub_pos.mpr c₂))] with k h₁ h₂
  have j₁ := (prefixInsert_bounds (α:=α) hg hb X (u.1 k) b r.ne').1
  have j₂ := (prefixInsert_bounds (α:=α) hg hb X (v.1 (φ k)) b r.ne').2
  apply lt_of_mul_lt_mul_left _ r.le
  linarith only [j₁,j₂,h₂,mul_lt_mul_of_pos_left h₁ r]

theorem forward_unique (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (u : tracks i t) (v : tracks j t) (p : Tendsto φ atTop atTop)
    (m : Tendsto (fun k => forwardGrid hg hb X α (φ k) (j (φ k))) atTop (𝓝 η)) :
    Tendsto (fun k => forwardGrid hg hb X α k (i k)) atTop (𝓝 η) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨C,h⟩ ⟨L,l⟩
  have b : Tame F := by
    refine ⟨l.continuous.measurable,C+|F 0|,fun x => ?_⟩
    have r := h x 0
    rw [Real.dist_eq] at r
    simpa only [sub_add_cancel] using (abs_add_le (F x-F 0) (F 0)).trans
      (add_le_add_left r |F 0|)
  rw [tendsto_order]
  constructor
  · intro a ha
    have n : Tame (-F) := by
      obtain ⟨y,c,e⟩ := b
      exact ⟨y.neg,c,fun x => by simpa using e x⟩
    have o : (∫ y, (-F) y ∂η.toMeasure) < -a := by simpa [integral_neg] using ha
    simpa [integral_neg] using weak_upper hg hb X u v p m n l.neg o
  exact fun _ ha => weak_upper hg hb X u v p m b l ha

def timeClamp (t : ℝ) := max 0 (min t 1)
theorem clamp_clock (t : ℝ) : timeClamp t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_right ..)⟩

theorem clamp_own (a : t ∈ Set.Icc (0:ℝ) 1) : timeClamp t = t := by
  rw [timeClamp,min_eq_left a.2,max_eq_right a.1]

def actualForward (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (η : ℝ → ProbabilityMeasure ℝ) :=
  ∀ t i, tracks i (timeClamp t) →
    Tendsto (fun k => forwardGrid hg hb X α k (i k)) atTop (𝓝 (η t))

theorem construct_forward (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] : ∃ η, actualForward hg hb X α η := by
  have a (t : ℝ) := tracks_floor (r:=fun _ => timeClamp t)
    (fun _ => clamp_clock t) tendsto_const_nhds
  choose η φ m e using fun t => forward_compact hg hb X α (a t)
  exact ⟨η,fun t _ u => forward_unique hg hb X u (a t) (m t).tendsto_atTop (e t)⟩
-- REPORTS
end SK
end
end
#check SK.weak_upper
#print axioms SK.weak_upper
#check SK.forward_unique
#print axioms SK.forward_unique
#check SK.clamp_clock
#print axioms SK.clamp_clock
#check SK.clamp_own
#print axioms SK.clamp_own
#check SK.construct_forward
#print axioms SK.construct_forward
