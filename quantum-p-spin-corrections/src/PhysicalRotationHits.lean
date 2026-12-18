module

public import PhysicalWindowVariance
public import PhysicalFrozenCropTransfer
@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open MeasureTheory Filter
open scoped ENNReal
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Labels Paper3.Cut
variable {n : ℕ}

theorem rotation_ae_ne (T c : ℝ) : ∀ᵐ r ∂rotationProb T, r ≠ c := by
  unfold rotationProb Latest.timeLaw
  apply Measure.ae_smul_measure _ _
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp only [not_not]
  rw [show {a : ℝ | a=c} = {c} by ext t; simp]
  exact measure_singleton c

theorem rotation_avoids_piecewise_cut {ι : Type} [Fintype ι] (T δ : ℝ) (M : ℕ)
    (w : ι → ℝ) :
    ∀ᵐ r ∂rotationProb T, ∀ j ≤ M, ∀ a, rotateClocks T r w a ≠ (j:ℝ)*δ := by
  apply ae_all_iff.mpr
  intro j
  by_cases h : j≤M
  · filter_upwards [(ae_all_iff.mpr (fun a => rotation_ae_ne T (w a - (j:ℝ)*δ))),
      (ae_all_iff.mpr (fun a => rotation_ae_ne T (w a + T - (j:ℝ)*δ)))] with r h₁ h₂
    intro _ a ha
    unfold rotateClocks onCircle at ha
    split at ha
    · exact h₁ a (by linarith)
    · exact h₂ a (by linarith)
  · exact ae_of_all _ (fun _ hj => False.elim (h hj))

theorem rotate_valid_clock {ι : Type} {w : ι → ℝ} {T r : ℝ} (hr : r ∈ Set.Icc 0 T)
    (hw : ∀ a, w a ∈ Set.Ioc 0 T) :
    ∀ a, rotateClocks T r w a ∈ Set.Ioc 0 T := by
  intro a
  have ha := hw a
  change 0<w a ∧ w a≤T at ha
  change 0≤r ∧ r≤T at hr
  unfold rotateClocks onCircle
  split
  · constructor <;> linarith
  · rename_i hh
    push Not at hh
    exact ⟨by linarith,by linarith⟩

theorem sample_cut_matches {p M : ℕ} {δ T r : ℝ} (q : Profile n) (x : Spin n)
    (w : Slots q → ℝ) (hw : ∀ a, w a ∈ Set.Ioc 0 T) (hT : T=(M:ℝ)*δ)
    (hr : r ∈ Set.Icc 0 T) (hδ : 0<δ) (j : Fin M) :
    cutFeature p δ (twice q) (atTime (site (twice q)) x w r) (rotateClocks T r w) j.val =
    FrozenUpper.physical_feature p (state (pack x q (nest q w)) (sampleCut T δ j.val r)) := by
  have ht : 0≤(j.val:ℝ)*δ := by positivity
  have htT : (j.val:ℝ)*δ≤T := by
    have hj : (j.val:ℝ)≤M := by exact_mod_cast j.isLt.le
    rw [hT]; exact mul_le_mul_of_nonneg_right hj hδ.le
  have hc : finalSpin (site (twice q)) x=x := by
    rw [finalSpin,site_count,closed_iff]
    intro i
    simp [twice]
  unfold cutFeature sampleCut onCircle
  rw [actual_pack_state]
  split
  · rename_i hh
    have he := circSecond_state (site (twice q)) x w (fun a => (hw a).2)
      (T:=T) (r:=r) (t:=(j.val:ℝ)*δ) (by linarith) htT hc
    rw [he]
    congr 2
    ring
  · rename_i hh
    push Not at hh
    have he := circFirst_state (site (twice q)) x w (fun a => (hw a).1)
      (T:=T) (r:=r) (t:=(j.val:ℝ)*δ) ht (by linarith)
    rw [he]
    congr 2
    ring

/-- Deterministic sufficiency of one favorable common rotation for literal masks on
    the original periodic path; bad equal-cut clocks are removed separately with no
    assumption on jump counts. -/
theorem physical_rotation_hits (hn : 0<n) (p m : ℕ) {δ : ℝ} (hδ : 0<δ)
    (q : Profile n) (x : Spin n) (w : Slots q → ℝ) {e α r : ℝ}
    (hr : r ∈ Set.Icc 0 (((m:ℝ)+1)*δ))
    (hw : ∀ a, w a ∈ Set.Ioc 0 (((m:ℝ)+1)*δ))
    (hact : (activeCount (twice q):ℝ)≤(n:ℝ)*α)
    (hdef : 1-‖bareFeatureMean p (((m:ℝ)+1)*δ) (pack x q (nest q w))‖^2 ≤ e)
    (hno : ∀ j ≤ m+1, ∀ a, rotateClocks (((m:ℝ)+1)*δ) r w a ≠ (j:ℝ)*δ)
    (hc : ∀ j : Fin (m+1),
      ‖FrozenUpper.physical_feature p (state (pack x q (nest q w))
          (sampleCut (((m:ℝ)+1)*δ) δ j.val r)) -
        bareFeatureMean p (((m:ℝ)+1)*δ) (pack x q (nest q w))‖ ≤ Real.sqrt (Real.sqrt e)) :
    rotateTogether (((m:ℝ)+1)*δ) r (pack x q (nest q w)) ∈
      frozenManyEvent p δ α (Real.sqrt ((m+1:ℕ)*e)+Real.sqrt (Real.sqrt e)) m := by
  let T := ((m:ℝ)+1)*δ
  let ω := pack x q (nest q w)
  let y := atTime (site (twice q)) x w r
  let v := rotateClocks T r w
  let z := bareFeatureMean p T ω
  have hT : 0<T := by dsimp [T]; positivity
  have hT' : T=((m+1:ℕ):ℝ)*δ := by simp [T]
  have hrot : rotateTogether T r ω = pack y q (nest q v) :=
    pack_rotates q x w T r
  have hv := rotate_valid_clock hr hw
  have hclosed : finalSpin (site (twice q)) y=y := by
    rw [finalSpin,site_count,closed_iff]
    intro i
    simp [twice]
  have hb (j : ℕ) (hj : j<m+1) :
      ‖cutFeature p δ (twice q) y v j-z‖ ≤ Real.sqrt (Real.sqrt e) := by
    rw [sample_cut_matches q x w hw hT' hr hδ ⟨j,hj⟩]
    exact hc ⟨j,hj⟩
  have hb' (j : ℕ) (hj : j≤m+1) :
      ‖cutFeature p δ (twice q) y v j-z‖ ≤ Real.sqrt (Real.sqrt e) := by
    rcases lt_or_eq_of_le hj with h | rfl
    · exact hb j h
    · have hz := hb 0 (by omega)
      have hstart := positive_clocks_start y v (fun a => (hv a).1)
      have hlast : atTime (site (twice q)) y v T=y :=
        (at_end _ _ _ _ (fun a => (hv a).2)).trans hclosed
      unfold cutFeature at hz ⊢
      rw [← hT',hlast]
      simpa [hstart] using hz
  have hm (j : ℕ) (hj : j≤m) :
      ‖clockWindowFeature p δ (twice q) y v j-z‖ ≤ Real.sqrt ((m+1:ℕ)*e) := by
    apply actual_window_control hn p (m+1) hδ (twice q) y v z (j:=j) (hj:=by omega)
    rw [← hT']
    have hinv := rotate_packed_action q x w
      (fun s => ‖FrozenUpper.physical_feature p s-z‖^2) hr.1 hr.2 hw
    change actionV T _ (rotateTogether T r ω) = actionV T _ ω at hinv
    rw [hrot,original_variance_action hn p hT ω] at hinv
    unfold actionV at hinv
    simp_rw [actual_pack_state] at hinv
    exact hinv.trans_le (mul_le_mul_of_nonneg_left hdef hT.le)
  change rotateTogether T r ω ∈ _
  rw [hrot,pack_mem_frozenMany]
  simpa only [hclosed] using (window_geometry_implies_mask p hδ α _ _ m (twice q) y v z hact
    (fun a => (hv a).1) (fun a => (hv a).2) hno hb' hm)

#print axioms physical_rotation_hits
end Paper3.OpenGlue
