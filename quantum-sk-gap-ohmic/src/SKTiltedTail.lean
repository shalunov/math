module
public import SKMarkedLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}
variable {r δ ε : ℝ} {n : ℕ}

theorem distant_cell_mass (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (K : Kern) (g : Sample n) (s : Finset Kern) (u : β^2/4*(9*r)^2 ≤ δ)
    (v : ∀ D ∈ s, contactValue β (samplePressure Γ β 1 (-(β^2/4)) g) K D ≤
      samplePressure Γ β 1 0 g K - 2*δ) :
    (tiltedPathLaw Γ β K g).real (onNet β r s n) ≤ s.card * Real.exp (-(n*δ)) := by
  let R := samplePressure Γ β 1 0 g K
  have c := continuum_cover hg hb 1 0 (by positivity : 0 ≤ β^2/4) K g
    (fun D : s => D.1) (δ := (9*r)^2) (net_meas β r s n) (fun p e => by
      obtain ⟨D,hD,t⟩ := e
      exact ⟨⟨D,hD⟩,t⟩)
  erw [Finset.sum_attach s (fun D => touched Γ β 1 0 (β^2/4) K D g)] at c
  have w (D) (hD : D ∈ s) :
      touched Γ β 1 0 (β^2/4) K D g ≤ Real.exp (n*(R-2*δ)) := by
    rw [touched_exp hg hb hn]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (v D hD) (Nat.cast_nonneg n))
  rw [tilted_real hg hb _ _ (net_meas β r s n),div_le_iff₀ (volume_pos hg hb ..)]
  refine (c.trans (mul_le_mul_of_nonneg_left (sum_le_sum w) (Real.exp_pos _).le)).trans ?_
  have z : Real.exp (n*R) = volumeZ Γ β 1 0 K g := by
    unfold R samplePressure
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Real.exp_log (volume_pos hg hb ..)]
  rw [sum_const,nsmul_eq_mul,mul_left_comm,← z,mul_assoc (s.card:ℝ),← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg n)])) (Nat.cast_nonneg _)

theorem distant_cells (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (K : Kern) (s : Finset Kern) (hd : 0 < δ) (u : β^2/4*(9*r)^2 ≤ δ)
    (v : ∀ D ∈ s, 5*δ < envelope β F K - contactValue β F K D) :
    ∃ B : ∀ n, Set (Sample n), SmallEvent disorder B ∧
      ∀ᶠ n in atTop, ∀ g ∉ B n, (tiltedPathLaw Γ β K g).real (onNet β r s n) ≤
        s.card * Real.exp (-(n*δ)) := by
  let j (D : Kern) : ℝ × Kern := (-(β^2/4),shiftedMark (β^2/4) K D)
  let S := insert (0,K) (s.image j)
  refine ⟨_,small_menu S (exception_small hg hb hd),?_⟩
  have e : ∀ᶠ n in atTop, ∀ D ∈ s, 4*δ < physicalPressure n Γ β K -
      contactValue β (correctedPressure n Γ β 1) K D :=
    (eventually_all_finset s).mpr fun D d => ((marked_pressure_limit hg hb h K).sub
      (pass_contact h K D)).eventually (lt_mem_nhds (by linarith [v D d]))
  filter_upwards [eventually_gt_atTop 0,e] with n hn q
  intro g b
  have p (x) (hx : x ∈ S) : |centeredMark Γ β x.1 x.2 g| < δ :=
    lt_of_not_ge fun l => b (Set.mem_iUnion₂.mpr ⟨x,hx,l⟩)
  apply distant_cell_mass hg hb hn K g s u
  intro D d
  have f := (abs_lt.mp (p (0,K) (Finset.mem_insert_self ..))).1
  have t := (abs_lt.mp (p (j D) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem j d)))).2
  have a := q D d
  unfold contactValue
  unfold contactValue physicalPressure correctedPressure at a
  simp only [j,centeredMark,one_pow,one_mul] at f t a
  linarith

theorem tilted_net (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (hr : 0 < r) (hd : 0 < δ) :
    ∃ (s : Finset Kern) (A : ℝ), 0 < A ∧ ∀ n : ℕ, 0 < n → ∀ g : Sample n,
      (tiltedPathLaw Γ β K g).real (onNet β r s n)ᶜ ≤ A * Real.exp (-(n*δ)) := by
  obtain ⟨s,A,hA,a⟩ := strong_net hg hb hr (by positivity : 0 < 2*‖K‖ + δ)
  refine ⟨s,A,hA,fun n hn g => ?_⟩
  have m := (net_meas β r s n).compl
  rw [tilted_real hg hb _ _ m,div_le_iff₀ (volume_pos hg hb ..)]
  refine (tilted_cut hg hb g K 0 m).trans (mul_le_mul_of_nonneg_right ?_ (volume_pos hg hb ..).le)
  refine (mul_le_mul_of_nonneg_left (a n hn (energy g)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,abs_zero,add_zero]
  congr 2
  ring

-- REPORTS
end SK
end
end
#check SK.distant_cell_mass
#print axioms SK.distant_cell_mass
#check SK.distant_cells
#print axioms SK.distant_cells
#check SK.tilted_net
#print axioms SK.tilted_net
