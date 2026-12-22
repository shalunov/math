module
public import StrictTropCharacter14

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {W : Set (Point n)}

private theorem wt_bound (a : Row n) (z : Fin n → ℝ) :
    wt a z ≤ (∑ i, |(a i : ℝ)|) * ‖z‖ := by
  rw [wt,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (abs_nonneg _))

/-- On a toric curve a nonconstant character is detected by at least one
actual tropical weight. The leading log may hide a slower scale, so use
the bivariate eliminant at the second scale to exclude that case. -/
theorem character_detected (hc : ClosedG W) (hir : Irred W) (hd : ¬AtLeast W Prod.snd 2)
    (a : Row n) (hn : ∀ c : ℂ, ∃ p ∈ W, chi a p.2 ≠ c) :
    ∃ w ∈ Trop W, wt a w ≠ 0 := by
  classical
  apply with_generic hir
  intro K _ _ _ q hq
  let A : Rows 1 n := fun _ => a
  have ht := single_independence hc hq A (.inr 0) hn
  have ht' : Transcendental ℂ (values q (character a)) := algebraicIndependent_unique_type_iff.mp ht
  obtain ⟨c,hc'⟩ := signal_lattice hc hq (character a) ht'
  have big (R : ℝ) : ∃ p ∈ W, R < Real.log ‖chi a p.2‖ := by
    obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp R + ‖c‖)
    obtain ⟨p,hp,he⟩ := hc' m
    change chi a p.2 = c + m at he
    have nz : chi a p.2 ≠ 0 := mon_torus A (hc.1 p hp) 0
    refine ⟨p,hp,(Real.lt_log_iff_exp_lt (norm_pos_iff.mpr nz)).mpr ?_⟩
    have hnorm : (m:ℝ) ≤ ‖chi a p.2‖ + ‖c‖ := by
      rw [he]; simpa only [add_sub_cancel_left,Complex.norm_natCast] using norm_sub_le (c+(m:ℂ)) c
    linarith
  let C : ℝ := ∑ i, |(a i : ℝ)|
  have Cz : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  choose p hp hR using fun j : ℕ => big (((j:ℝ)+1)*(C+1))
  let t (j : ℕ) := chi a (p j).2
  have hj (j : ℕ) : (j:ℝ)+1 < Real.log ‖t j‖ := by
    have := hR j
    change _ < Real.log ‖t j‖ at this
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) Cz]
  have hs (j : ℕ) : (j:ℝ)+1 < ‖logvec (p j).2‖ := by
    have h := wt_bound a (logvec (p j).2)
    rw [← log_chi _ _ (hc.1 _ (hp j))] at h
    change _ ≤ C * _ at h
    by_contra! hh
    nlinarith [mul_le_mul_of_nonneg_left hh Cz,hR j]
  let b (j : ℕ) := ‖logvec (p j).2‖⁻¹
  let v (j : ℕ) := b j • logvec (p j).2
  have pos (j : ℕ) : 0 < ‖logvec (p j).2‖ := lt_trans (by positivity) (hs j)
  have vsp (j : ℕ) : v j ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [v,b,norm_smul,inv_mul_cancel₀ (pos j).ne']
  obtain ⟨w,hsp,φ,hmono,hw⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).tendsto_subseq vsp
  have h0 : Tendsto b atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_mono (fun j : ℕ => (show (j : ℝ) ≤ ‖logvec (p j).2‖ by linarith [hs j]))
      tendsto_natCast_atTop_atTop
  have growth : Tendsto (fun j => Real.log ‖t j‖) atTop atTop :=
    tendsto_atTop_mono (fun j : ℕ => (show (j : ℝ) ≤ Real.log ‖t j‖ by linarith [hj j]))
      tendsto_natCast_atTop_atTop
  refine ⟨w,log_limit (p ∘ φ) (fun j => hp _) (fun j => hc.1 _ (hp _))
    (b ∘ φ) (fun j => inv_pos.mpr (pos _)) (h0.comp hmono.tendsto_atTop) w hw,?_⟩
  intro wt0
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    have eq : w = 0 := funext h
    simp [eq] at hsp
  have Cw : Continuous (wt a) := by unfold wt; fun_prop
  have urate := Cw.continuousAt.tendsto.comp hw
  rw [wt0] at urate
  have ut : Tendsto (fun j => b (φ j) * Real.log ‖t (φ j)‖) atTop (𝓝 0) := by
    apply urate.congr
    intro j
    simp only [Function.comp_apply,v,wt_smul,t,log_chi a _ (hc.1 _ (hp _))]
  obtain ⟨P,hP,he⟩ := character_equation hc hir hd a i
  exact no_lex_escape (t ∘ φ) (fun j => (p (φ j)).2 i)
    (fun j => mon_torus A (hc.1 _ (hp _)) 0) (fun j => hc.1 _ (hp _) i)
    (b ∘ φ) (fun j => inv_pos.mpr (pos _)) (h0.comp hmono.tendsto_atTop)
    (growth.comp hmono.tendsto_atTop) ut (tendsto_pi_nhds.mp hw i) hi hP (fun j => he _ (hp _))

theorem constant_iff_trop_annihilator (hc : ClosedG W) (hir : Irred W)
    (hd : ¬AtLeast W Prod.snd 2) (a : Row n) :
    (∃ c : ℂ, ∀ p ∈ W, chi a p.2 = c) ↔ ∀ w ∈ Trop W, wt a w = 0 := by
  constructor
  · rintro ⟨c,hc'⟩ w hw
    by_cases ez : a = 0
    · simp [wt,ez]
    obtain ⟨p,hp⟩ := hir.1
    have nz : chi a p.2 ≠ 0 := mon_torus (fun _ : Fin 1 => a) (hc.1 _ hp) 0
    exact character_annihilates ez ((hc' p hp) ▸ nz) hc' hw
  · intro h
    by_contra! hn
    obtain ⟨w,hw,he⟩ := character_detected hc hir hd a hn
    exact he (h w hw)

end EAC.ResultI.StrictCone
end
