module
public import Weight
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {n : ℕ} {K V : Set (Point n)} {p v : Point n} {D : Point n → Vec n}

/-- A holomorphic function detecting a regular open piece. The compact
set and the entire variety may contain singular points. -/
def RegularTest (V K : Set (Point n)) (v : Point n) :=
  ∃ P : Point n → ℂ, ContinuousOn P K ∧ P v ≠ 0 ∧
    ∀ p ∈ K, P p ≠ 0 → RegularAt V p ∧ ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ P q

theorem peak_bound {A B u v c : ℝ} (hc : 0 < c) (hu : 0 < u) (hv : 0 < v)
    (hA : c/4 ≤ A) (hB : B ≤ 8*c) (h : A/u ≤ B/v) : v ≤ 32*u := by
  have h' := (div_le_div_iff₀ hu hv).mp h
  have ha := (mul_le_mul_of_nonneg_right hA hv.le).trans
    (h'.trans (mul_le_mul_of_nonneg_right hB hu.le))
  exact le_of_mul_le_mul_left (by linarith : c*v ≤ c*(32*u)) hc

/-- Compact lifting without analytic selection, including a singular
exceptional set cut out by a detector. The constant 32 is harmless
because the center residual tends to zero. -/
theorem barrier_zero (hk : IsCompact K) (hv : v ∈ K) (hr : RegularTest V K v)
    (hc : ContinuousOn D K)
    (hi : ∀ p ∈ K, energy (D p) ≤ 32*energy (D v) → K ∈ 𝓝[V] p)
    (hd : ∀ p ∈ K, ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ D y) :
    ∃ p ∈ K, D p = 0 := by
  by_contra! hn
  obtain ⟨P,hP,hvP,hreg⟩ := hr
  obtain ⟨B,hB,hb⟩ := embed_bounds hk
  obtain ⟨t,ht,htv,htb⟩ := power_bounds hk hv hP hvP
  let A (q : Point n) := (‖P q‖ ^ t)^2 * energy (embed B q)
  let G (q : Point n) := A q / energy (D q)
  have hpos (q) (hq : q ∈ K) : 0 < energy (D q) := energy_pos (hn q hq)
  have hC : Continuous (fun q : Point n => energy (embed B q)) := by
    simp only [embed_energy]
    exact continuous_const.add (continuous_energy.comp (continuous_pi coord_cont))
  have hG : ContinuousOn G K := by
    have hA : ContinuousOn A K :=
      ((hP.norm.rpow_const (fun _ _ => Or.inr ht.le)).pow 2).mul hC.continuousOn
    exact hA.div (continuous_energy.comp_continuousOn hc) fun q hq => (hpos q hq).ne'
  obtain ⟨p,hp,hm⟩ := hk.exists_isMaxOn ⟨v,hv⟩ hG
  have hBp : 0 < ‖B‖^2 := pow_pos (norm_pos_iff.mpr hB) 2
  have hA : ‖B‖^2/4 ≤ A v := by
    have h1 : 1/4 ≤ (‖P v‖^t)^2 := by nlinarith
    rw [show ‖B‖^2/4 = 1/4*‖B‖^2 by ring]
    exact mul_le_mul h1 (hb v hv).1 hBp.le (sq_nonneg _)
  have hPp : P p ≠ 0 := by
    have h1 : 0 < G p := (div_pos ((by positivity : 0 < ‖B‖^2/4).trans_le hA)
      (hpos v hv)).trans_le (hm hv)
    intro he
    simp [G,A,he,Real.zero_rpow ht.ne'] at h1
  have hA' : A p ≤ 8*‖B‖^2 := by
    have h1 : (‖P p‖^t)^2 ≤ 4 := by
      nlinarith [htb p hp,Real.rpow_nonneg (norm_nonneg (P p)) t]
    rw [show 8*‖B‖^2 = 4*(2*‖B‖^2) by ring]
    exact mul_le_mul h1 (hb p hp).2 (energy_nonneg _) (by norm_num)
  have hin := hi p hp (peak_bound hBp (hpos v hv) (hpos p hp) hA hA' (hm hv))
  obtain ⟨ha,hhol⟩ := hreg p hp hPp
  obtain ⟨w,hw,hwn,he⟩ := local_power t hhol hPp
  apply no_peak hB ha (hd p hp) (hn p hp) hw hwn (C := G p)
  · rw [he]
    exact (div_mul_cancel₀ (A p) (hpos p hp).ne').symm
  · filter_upwards [hin] with q hq
    rw [he]
    exact (div_le_iff₀ (hpos q hq)).mp (hm hq)
end EAC.ResultI
end
