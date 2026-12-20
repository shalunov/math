module

public import SKFockOccupations

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {L : Type*}

/-- The actual real Hilbert space for one spin and a finite set of modes. -/
abbrev Fock (L : Type*) := lp (fun _ : Index L => ℝ) 2

theorem square_summable_iff {I : Type*} (u : I → ℝ) :
    Summable (fun q => (u q)^2) ↔ Memℓp u 2 := by
  rw [memℓp_gen_iff (by simp : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast,
    Real.norm_eq_abs, sq_abs]

theorem norm_sq_occupation (u : Fock L) : ‖u‖ ^ 2 = ∑' q, (u q)^2 := by
  simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast,
    Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) u

theorem square_summable (u : Fock L) : Summable (fun q => (u q)^2) :=
  (square_summable_iff _).mpr (lp.memℓp u)

variable [DecidableEq L]

theorem successor_tsum (j : L) (f : Index L → ℝ)
    (hf : ∀ q, ¬ 0 < q.2 j → f q = 0) :
    (∑' q, f (up j q)) = ∑' q, f q := by
  let s : Set (Index L) := {q | 0 < q.2 j}
  calc
    _ = ∑' q : s, f q := (successorEquiv j).tsum_eq (fun q : s => f q)
    _ = ∑' q, s.indicator f q := tsum_subtype s f
    _ = _ := tsum_congr fun q => by
      by_cases hq : q ∈ s
      · exact Set.indicator_of_mem hq f
      · rw [Set.indicator_of_notMem hq, hf q hq]

theorem successor_summable_iff (j : L) (f : Index L → ℝ)
    (hf : ∀ q, ¬ 0 < q.2 j → f q = 0) :
    Summable (fun q => f (up j q)) ↔ Summable f := by
  let s : Set (Index L) := {q | 0 < q.2 j}
  have he := (successorEquiv j).summable_iff (f := fun q : s => f q)
  have hs := summable_subtype_iff_indicator (s := s) (f := f)
  have hi : s.indicator f = f := funext fun q => by
    by_cases hq : q ∈ s
    · exact Set.indicator_of_mem hq f
    · rw [Set.indicator_of_notMem hq, hf q hq]
  rw [hi] at hs
  exact he.trans hs

def ModeDomain (j : L) (u : Index L → ℝ) : Prop :=
  Summable (fun q => ((q.2 j : ℝ) + 1) * (u q)^2)

theorem raise_square_summable (j : L) {u : Index L → ℝ} (hu : ModeDomain j u) :
    Summable (fun q => (raise j u q)^2) := by
  apply (successor_summable_iff j _ (fun q hq => by simp [raise, hq])).mp
  exact hu.congr fun q => by
    rw [raise_at_up, mul_pow, Real.sq_sqrt (by positivity)]

theorem lower_square_summable (j : L) {u : Index L → ℝ} (hu : ModeDomain j u) :
    Summable (fun q => (lower j u q)^2) := by
  have h : Summable (fun q => (q.2 j : ℝ) * (u q)^2) :=
    hu.of_nonneg_of_le (fun _ => by positivity)
      (fun _ => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  exact (h.comp_injective (up_injective j)).congr fun q => by
    rw [lower, mul_pow, Real.sq_sqrt (by positivity)]
    simp

noncomputable def creator (j : L) (u : Index L → ℝ) (hu : ModeDomain j u) : Fock L :=
  ⟨raise j u, (square_summable_iff _).mp (raise_square_summable j hu)⟩

noncomputable def annihilator (j : L) (u : Index L → ℝ) (hu : ModeDomain j u) : Fock L :=
  ⟨lower j u, (square_summable_iff _).mp (lower_square_summable j hu)⟩

theorem creator_norm_sq (j : L) (u : Index L → ℝ) (hu : ModeDomain j u) :
    ‖creator j u hu‖ ^ 2 = ∑' q, ((q.2 j : ℝ) + 1) * (u q)^2 := by
  rw [norm_sq_occupation]
  change (∑' q, (raise j u q)^2) = _
  rw [← successor_tsum j _ (fun q hq => by simp [raise, hq])]
  apply tsum_congr
  intro q
  rw [raise_at_up, mul_pow, Real.sq_sqrt (by positivity)]

theorem annihilator_norm_sq (j : L) (u : Index L → ℝ) (hu : ModeDomain j u) :
    ‖annihilator j u hu‖ ^ 2 = ∑' q, (q.2 j : ℝ) * (u q)^2 := by
  rw [norm_sq_occupation]
  change (∑' q, (lower j u q)^2) = _
  rw [← successor_tsum j (fun q => (q.2 j : ℝ) * (u q)^2) (fun q hq => by
    have hz : q.2 j = 0 := by omega
    simp [hz])]
  apply tsum_congr
  intro q
  rw [lower, mul_pow, Real.sq_sqrt (by positivity)]
  simp

theorem creator_annihilator_adjoint_identity (j : L) (u v : Fock L)
    (hu : ModeDomain j u) (hv : ModeDomain j v) :
    inner ℝ (creator j u hu) v = inner ℝ u (annihilator j v hv) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  change (∑' q, inner ℝ (raise j u q) (v q)) = ∑' q, inner ℝ (u q) (lower j v q)
  rw [← successor_tsum j _ (fun q hq => by simp [raise, hq])]
  apply tsum_congr
  intro q
  rw [raise_at_up, lower]
  simp only [Real.inner_apply]
  ring

variable [Fintype L]

/-- Exact diagonal resolvent multiplier in the original occupation basis. -/
noncomputable def freeMultiply (Ω : L → ℝ) (R : ℝ) (u : Index L → ℝ)
    (q : Index L) : ℝ := u q / (energy Ω q + R)

omit [DecidableEq L] in
theorem scalar_ladder_resolvent_bound (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (R : ℝ) (hR : 0 < R) (j : L) (q : Index L) :
    ((q.2 j : ℝ) + 1) / (energy Ω q + R)^2 ≤ 1 / (4 * Ω j * R) + 1 / R^2 := by
  have hj := hΩ j
  have hE := energy_nonneg Ω (fun j => (hΩ j).le) q
  have hden : 0 < (energy Ω q + R)^2 := by positivity
  have hmain : (q.2 j : ℝ) * (4 * Ω j * R) ≤ (energy Ω q + R)^2 := by
    have hm := mul_le_mul_of_nonneg_left
      (occupation_mul_le_energy Ω (fun j => (hΩ j).le) q j)
      (show 0 ≤ 4 * R by positivity)
    nlinarith [sq_nonneg (energy Ω q - R)]
  have hconst : R^2 ≤ (energy Ω q + R)^2 :=
    (sq_le_sq₀ hR.le (by positivity)).2 (by linarith)
  rw [add_div]
  apply add_le_add
  · apply (div_le_div_iff₀ hden (by positivity : 0 < 4 * Ω j * R)).2
    simpa using hmain
  · apply (div_le_div_iff₀ hden (by positivity : 0 < R^2)).2
    simpa using hconst

omit [DecidableEq L] in
theorem free_resolvent_mode_domain (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (R : ℝ) (hR : 0 < R) (j : L) (u : Fock L) :
    ModeDomain j (freeMultiply Ω R u) := by
  apply Summable.of_nonneg_of_le (f := fun q =>
    (1 / (4 * Ω j * R) + 1 / R^2) * (u q)^2) (fun _ => by positivity)
  · intro q
    simp only [freeMultiply, div_pow]
    calc
      _ = (((q.2 j : ℝ) + 1) / (energy Ω q + R)^2) * (u q)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (scalar_ladder_resolvent_bound Ω hΩ R hR j q) (sq_nonneg _)
  · exact (square_summable u).mul_left _

theorem creator_free_resolvent_norm_sq (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (R : ℝ) (hR : 0 < R) (j : L) (u : Fock L) :
    ‖creator j (freeMultiply Ω R u) (free_resolvent_mode_domain Ω hΩ R hR j u)‖^2 ≤
      (1 / (4 * Ω j * R) + 1 / R^2) * ‖u‖^2 := by
  rw [creator_norm_sq, norm_sq_occupation, ← tsum_mul_left]
  apply (free_resolvent_mode_domain Ω hΩ R hR j u).tsum_le_tsum _
    ((square_summable u).mul_left _)
  intro q
  simp only [freeMultiply, div_pow]
  calc
    _ = (((q.2 j : ℝ) + 1) / (energy Ω q + R)^2) * (u q)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (scalar_ladder_resolvent_bound Ω hΩ R hR j q) (sq_nonneg _)

theorem annihilator_free_resolvent_norm_sq (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (R : ℝ) (hR : 0 < R) (j : L) (u : Fock L) :
    ‖annihilator j (freeMultiply Ω R u) (free_resolvent_mode_domain Ω hΩ R hR j u)‖^2 ≤
      (1 / (4 * Ω j * R) + 1 / R^2) * ‖u‖^2 := by
  have h := free_resolvent_mode_domain Ω hΩ R hR j u
  rw [annihilator_norm_sq]
  calc
    _ ≤ ‖creator j (freeMultiply Ω R u) h‖^2 := by
      rw [creator_norm_sq]
      apply (h.of_nonneg_of_le (fun _ => by positivity)
        (fun _ => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))).tsum_le_tsum _ h
      intro q
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ _ := creator_free_resolvent_norm_sq Ω hΩ R hR j u

end SKFock

#print axioms SKFock.creator_norm_sq
#print axioms SKFock.annihilator_norm_sq
#print axioms SKFock.creator_annihilator_adjoint_identity
#print axioms SKFock.scalar_ladder_resolvent_bound
#print axioms SKFock.free_resolvent_mode_domain
#print axioms SKFock.creator_free_resolvent_norm_sq
#print axioms SKFock.annihilator_free_resolvent_norm_sq
