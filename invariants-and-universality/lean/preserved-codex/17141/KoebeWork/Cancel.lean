import KoebeWork.Self

/-! Cancellation of angular changes along an edge.
Between any two interior parameters, every vertex direction admits a lift.
After subtracting the lifted endpoint differences, each edge contribution
is constant. The remaining weighted vertex terms vanish by zero divergence.
Continuity gives the same equality at the endpoints. -/

namespace PlanarHost.Regular
open SimpleGraph unitInterval Real Finset
universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem cancel_source (h : G.Dart → ℝ)
    (hz : ∀ v, ∑ e : G.Dart, (if e.fst = v then h e else 0) = 0) (q : V → ℝ) :
    ∑ e : G.Dart, h e * q e.fst = 0 := by
  calc
    _ = ∑ e : G.Dart, ∑ v : V, (if e.fst = v then h e else 0) * q v := by
      apply sum_congr rfl
      intro e _
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    _ = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun v _ => by rw [← sum_mul, hz, zero_mul]

private theorem cancel_difference (h : G.Dart → ℝ) (ha : ∀ e, h e.symm = -h e)
    (hz : ∀ v, ∑ e : G.Dart, (if e.fst = v then h e else 0) = 0) (q : V → ℝ) :
    ∑ e : G.Dart, h e * (q e.snd - q e.fst) = 0 := by
  simp only [mul_sub, sum_sub_distrib, cancel_source h hz q, sub_zero]
  let rev : Equiv.Perm G.Dart := ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩
  rw [← Equiv.sum_comp rev (fun e => h e * q e.snd)]
  change ∑ e : G.Dart, h e.symm * q e.fst = 0
  simp only [ha, neg_mul, sum_neg_distrib, cancel_source h hz q, neg_zero]

private theorem constant_mod_angle {u : I → ℝ} (hu : Continuous u) (k : Angle)
    (hk : ∀ t, (u t : Angle) = k) : u 0 = u 1 := by
  have cover : IsCoveringMap ((↑) : ℝ → Angle) := AddCircle.isCoveringMap_coe (2 * π)
  have h : (fun _ : I => u 0) = u :=
    cover.eq_of_comp_eq continuous_const hu (funext fun t => (hk 0).trans (hk t).symm) 0 rfl
  exact congrFun h 1

theorem cancelChange (J : Regular G) (d : G.Dart) (h : G.Dart → ℝ)
    (ha : ∀ e, h e.symm = -h e)
    (hz : ∀ v, ∑ e : G.Dart, (if e.fst = v then h e else 0) = 0)
    (C : G.Dart → I → ℝ) (hc : ∀ e, Continuous (C e))
    (hl : ∀ e, ∃ k : Angle, ∀ t, t ≠ (0:I) → t ≠ 1 →
      (C e t : Angle) = ((J.p e.snd - J.γ d t).arg : Angle) -
        (J.p e.fst - J.γ d t).arg + k) :
    (∑ e : G.Dart, h e * C e 0) = ∑ e : G.Dart, h e * C e 1 := by
  let F (t : I) := ∑ e : G.Dart, h e * C e t
  have cf : Continuous F := continuous_finsetSum _ fun e _ => continuous_const.mul (hc e)
  have interior (a b : I) (ha₀ : 0 < a) (hb₁ : b < 1) (hab : a ≤ b) : F a = F b := by
    let T (s : I) := max a (min b s)
    have hT : Continuous T := continuous_const.max (continuous_const.min continuous_id)
    have ht₀ (t : I) : T t ≠ 0 := (ha₀.trans_le (le_max_left _ _)).ne'
    have ht₁ (t : I) : T t ≠ 1 := (lt_of_le_of_lt (max_le hab (min_le_left _ _)) hb₁).ne
    have zT : T 0 = a := max_eq_left ((min_le_right _ _).trans ha₀.le)
    have oT : T 1 = b := by unfold T; rw [min_eq_left hb₁.le, max_eq_right hab]
    have lifts (v : V) : ∃ q : I → ℝ, Continuous q ∧
        ∀ t, (q t : Angle) = (J.p v - J.γ d (T t)).arg := by
      refine wind_lift (f := fun t => J.p v - J.γ d (T t))
        (continuous_const.sub ((J.cont d).comp hT)) ?_
      intro t
      exact sub_ne_zero.mpr fun e => (J.avoid d v _ e.symm).elim (ht₀ t) (ht₁ t)
    choose A hA harg using lifts
    let residual (e : G.Dart) (t : I) := C e (T t) - (A e.snd t - A e.fst t)
    have constant (e : G.Dart) : residual e 0 = residual e 1 := by
      obtain ⟨k, hk⟩ := hl e
      apply constant_mod_angle (((hc e).comp hT).sub ((hA e.snd).sub (hA e.fst))) k
      intro t
      simp only [Pi.sub_apply, Function.comp_apply, Angle.coe_sub, hk _ (ht₀ t) (ht₁ t),
        harg, add_sub_cancel_left]
    have reduced (t : I) : ∑ e, h e * residual e t = F (T t) := by
      simp only [residual, mul_sub (h _) (C _ _) _, sum_sub_distrib]
      rw [cancel_difference h ha hz (fun v => A v t), sub_zero]
    have eq := sum_congr (s₁ := univ) rfl fun e _ => congrArg (h e * ·) (constant e)
    rwa [reduced, reduced, zT, oT] at eq
  have dense : Dense (Set.Ioo (0 : I) 1) := by
    intro t
    rw [closure_Ioo (show (0 : I) ≠ 1 from zero_ne_one)]
    exact ⟨t.property.1,t.property.2⟩
  have hr : J.ρ < 1 := lt_of_le_of_lt J.lt.le (symm_zero ▸ symm_lt_symm.mpr J.gt)
  have eq : F = fun _ => F J.ρ := by
    refine Continuous.ext_on dense cf continuous_const ?_
    intro t ht
    rcases le_total t J.ρ with hle | hle
    · exact interior t J.ρ ht.1 hr hle
    · exact (interior J.ρ t J.gt ht.2 hle).symm
  exact (congrFun eq 0).trans (congrFun eq 1).symm

end PlanarHost.Regular
