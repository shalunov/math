import KoebeWork.RegularBase
import KoebeWork.Lift

/-! Real angle change for the edge containing the moving observation point.
The two forward chord angles share one lift on the strict parameter triangle.
Clipping at the radial pieces makes both functions continuous at the ends. -/

namespace PlanarHost.Regular
open SimpleGraph unitInterval Real
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} (J : Regular G)

private theorem clipped_arg (d : G.Dart) (t : I) (ht : 0 < t) :
    (J.γ d (max t J.ρ) - J.p d.fst).arg = (J.γ d t - J.p d.fst).arg := by
  rcases le_total J.ρ t with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h, J.ray d t h, add_sub_cancel_left]
  exact (Complex.arg_real_mul _ (div_pos (show 0 < (t : ℝ) from ht)
    (show 0 < (J.ρ : ℝ) from J.gt))).symm

private theorem clipped_nonzero (d : G.Dart) (t : I) (ht : 0 < t) :
    J.γ d t - J.p d.fst ≠ 0 := by
  rw [← J.start d]
  exact sub_ne_zero.mpr ((J.simple d).ne ht.ne')

private theorem clipped_wind (d : G.Dart) {q : I → ℝ} (hq : Continuous q)
    (hl : ∀ t, 0 < t → (q t : Angle) = (J.γ d t - J.p d.fst).arg) :
    wind (fun u => J.γ d (tail J.ρ u) - J.p d.fst) = q 1 - q J.ρ := by
  have hc : Continuous (tail J.ρ) := continuous_tail.comp (continuous_const.prodMk continuous_id)
  have ht (u : I) : 0 < tail J.ρ u := by
    apply J.gt.trans_le
    change (J.ρ : ℝ) ≤ (tail J.ρ u : ℝ)
    rw [tail_val]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one _))
      (unitInterval.nonneg _))
  rw [wind_of_lift (hq.comp hc) (fun u => hl (tail J.ρ u) (ht u))]
  simp

theorem selfChange (d : G.Dart) :
    ∃ C : I → ℝ, Continuous C ∧
      C 0 = wind (fun u => J.γ d (tail J.ρ u) - J.p d.fst) ∧
      C 1 = -wind (fun u => J.γ d.symm (tail J.ρ u) - J.p d.snd) ∧
      ∀ t, t ≠ 0 → t ≠ 1 →
        (C t : Angle) = ((J.p d.snd - J.γ d t).arg : Angle) -
          (J.p d.fst - J.γ d t).arg + (π : Angle) := by
  obtain ⟨L, hL, hl⟩ := arc_lift (J.cont d) (J.simple d)
  let m (t : I) := max t J.ρ
  have hm (t : I) : 0 < m t := J.gt.trans_le (le_max_right _ _)
  have hs (t : I) : σ (m t) < 1 := by
    rw [← symm_zero]
    exact symm_lt_symm.mpr (hm t)
  have cm : Continuous m := continuous_id.max continuous_const
  let A (t : I) := L ⟨(0, m t), hm t⟩
  let B (t : I) := L ⟨(σ (m t), 1), hs t⟩
  have ca : Continuous A :=
    hL.comp ((continuous_const.prodMk cm).subtype_mk hm)
  have cb : Continuous B :=
    hL.comp (((continuous_symm.comp cm).prodMk continuous_const).subtype_mk hs)
  have ha (t : I) (ht : 0 < t) :
      (A t : Angle) = (J.γ d t - J.p d.fst).arg := by
    have h := hl ⟨(0,m t),hm t⟩
    change (A t : Angle) = (J.γ d (max t J.ρ) - J.γ d 0).arg at h
    rwa [J.start, J.clipped_arg d t ht] at h
  have nz (t : I) (ht : 0 < t) : J.γ d.symm t - J.p d.snd ≠ 0 :=
    J.clipped_nonzero d.symm t ht
  have hb (t : I) (ht : 0 < t) :
      (B t : Angle) = (J.p d.snd - J.γ d.symm t).arg := by
    have h := hl ⟨(σ (m t),1),hs t⟩
    change (B t : Angle) = (J.γ d 1 - J.γ d (σ (m t))).arg at h
    rw [J.finish, ← J.rev] at h
    rw [h, ← neg_sub, ← neg_sub (J.γ d.symm t) (J.p d.snd),
      Complex.arg_neg_coe_angle (nz _ (hm t)),
      Complex.arg_neg_coe_angle (nz t ht)]
    exact congrArg (fun x : ℝ => (x : Angle) + π) (J.clipped_arg d.symm t ht)
  have hb' (t : I) (ht : 0 < t) :
      ((B t + π : ℝ) : Angle) = (J.γ d.symm t - J.p d.symm.fst).arg := by
    rw [Angle.coe_add, hb t ht, ← neg_sub, Complex.arg_neg_coe_angle
      (nz t ht), add_assoc, Angle.coe_pi_add_coe_pi, add_zero]
    rfl
  have m0 : m 0 = m J.ρ := by simp only [m, max_eq_right J.gt.le, max_self]
  have m1 : m 1 = 1 := max_eq_left (unitInterval.le_one _)
  have ab : B 1 = A 1 := by
    apply congrArg L
    apply Subtype.ext
    simp only [m1, symm_one]
  have a0 : A 0 = A J.ρ := congrArg L (Subtype.ext (Prod.ext rfl m0))
  have b0 : B 0 = B J.ρ := congrArg L (Subtype.ext (Prod.ext (congrArg unitInterval.symm m0) rfl))
  refine ⟨fun t => B (σ t) - A t, (cb.comp continuous_symm).sub ca, ?_, ?_, ?_⟩
  · dsimp only
    rw [symm_zero, ab, a0, J.clipped_wind d ca ha]
  · have hw := J.clipped_wind d.symm (cb.add (continuous_const (y := π))) hb'
    change B (σ 1) - A 1 = -wind (fun u => J.γ d.symm (tail J.ρ u) - J.p d.symm.fst)
    simp only [symm_one, b0, hw, Pi.add_apply, ab]
    ring
  · intro t ht₀ ht₁
    have ht := pos_iff_ne_zero.mpr ht₀
    have ht' := pos_iff_ne_zero.mpr (mt symm_eq_zero.mp ht₁)
    rw [Angle.coe_sub, hb _ ht', ha _ ht, J.rev, symm_symm,
      ← neg_sub (J.γ d t) (J.p d.fst), Complex.arg_neg_coe_angle (J.clipped_nonzero d _ ht)]
    abel

end
end PlanarHost.Regular
