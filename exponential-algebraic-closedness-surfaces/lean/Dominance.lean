module
public import Rate
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

/-- Principal parts grouped on a punctured end. The coefficients can be
arbitrary nonzero meromorphic germs. No global curve or pole ordering is
part of this local data. -/
structure EndData (ι : Type) where
  b : ι → ℂ → ℂ
  p : ι → ℂ → ℂ
  coeff : ∀ i, UnitGerm (b i)
  phase : ∀ i, MeromorphicAt (p i) 0
  sep : ∀ i j, i ≠ j → polar (p i - p j)
  d : ℕ
  pos : 0 < d
  a : ι → ℂ
  limits : ∀ i, Leading (p i) d (a i)
  distinct : ∃ i j, a i ≠ a j

namespace EndData
variable {ι : Type} (E : EndData ι) {w : ℂ}

def f (i : ι) := term (E.b i) (E.p i)
theorem nonzero (hw : w ≠ 0) (i : ι) : ∀ᶠ x in toward w, E.f i (atEnd x) ≠ 0 := by
  filter_upwards [(approach hw).eventually (E.coeff i).2] with x hx
  exact mul_ne_zero hx (Complex.exp_ne_zero _)

theorem rate_limit (hw : w ≠ 0) (i : ι) :
    Tendsto (rate E.d (E.f i)) (toward w) (𝓝 (lead E.d (E.a i) w)) :=
  term_rate hw E.pos (E.coeff i) (E.limits i)

theorem comparison (hw : w ≠ 0) (i j : ι) {e : ℕ} (he : 0 < e)
    {c : ℂ} (hc : Leading (E.p i - E.p j) e c) :
    Tendsto (fun x => rate e (E.f i) x - rate e (E.f j) x)
      (toward w) (𝓝 (lead e c w)) := by
  have h := ((coeff_rate hw he (E.coeff i)).sub
    (coeff_rate hw he (E.coeff j))).add (phase_rate hw hc)
  rw [sub_zero,zero_add] at h
  apply h.congr'
  filter_upwards [(approach hw).eventually (E.coeff i).2,(approach hw).eventually (E.coeff j).2]
    with x hi hj
  simp only [f,rate,growth,term,Pi.sub_apply,Complex.sub_re,norm_mul,Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr hi) (Real.exp_pos _).ne',
    Real.log_mul (norm_ne_zero_iff.mpr hj) (Real.exp_pos _).ne',Real.log_exp]
  ring

def Wins (w : ℂ) (j : ι) :=
  ∃ᶠ x in toward w, ∀ i, growth (E.f i) (atEnd x) ≤ growth (E.f j) (atEnd x)

theorem wins_le {j : ι} (hj : E.Wins w j) (i : ι) (d : ℕ) :
    ∃ᶠ x in toward w, rate d (E.f i) x ≤ rate d (E.f j) x := by
  exact (hj.and_eventually (scale_pos w)).mono fun x h =>
    mul_le_mul_of_nonneg_left (h.1 i) (pow_nonneg h.2.le _)

theorem small_ratio (hw : w ≠ 0) (hr : RegularDirection E.p w) {j : ι}
    (hj : E.Wins w j) (i : ι) (hi : i ≠ j) :
    Tendsto (fun x => E.f i (atEnd x) / E.f j (atEnd x)) (toward w) (𝓝 0) := by
  obtain ⟨e,he,c,hc,hne⟩ := hr i j hi
  have h := E.comparison hw i j he hc
  have hl : lead e c w < 0 := lt_of_le_of_ne
    (le_of_tendsto_of_tendsto_of_frequently h tendsto_const_nhds
      ((E.wins_le hj i e).mono fun _ hh => sub_nonpos.mpr hh)) hne
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' := (scale_pow w he).mul_const (Real.log ε)
  rw [zero_mul] at hε'
  filter_upwards [h.eventually_lt hε' hl,scale_pos w,E.nonzero hw i,E.nonzero hw j]
    with x hx hp h₁ h₂
  rw [dist_zero_right,norm_div]
  apply (Real.log_lt_log_iff (div_pos (norm_pos_iff.mpr h₁) (norm_pos_iff.mpr h₂)) hε).mp
  rw [Real.log_div (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂)]
  apply lt_of_mul_lt_mul_left _ (pow_nonneg hp.le e)
  rw [mul_sub]
  exact hx

variable [Fintype ι] [Nonempty ι]
def g := exponentialSum Finset.univ E.b E.p

theorem winner (w : ℂ) : ∃ j, E.Wins w j := by
  have : (toward w).NeBot := by unfold toward; infer_instance
  apply frequently_exists.mp
  apply Eventually.frequently
  apply Eventually.of_forall
  intro x
  obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun i => growth (E.f i) (atEnd x)) Finset.univ_nonempty
  exact ⟨j,fun i => h i (Finset.mem_univ _)⟩

theorem dominant (hw : w ≠ 0) (hr : RegularDirection E.p w) :
    Tendsto (rate E.d E.g) (toward w) (𝓝 (envelope E.d E.a w)) ∧
      (∀ᶠ x in toward w, E.g (atEnd x) ≠ 0) := by
  classical
  obtain ⟨j,hj⟩ := E.winner w
  have hm : envelope E.d E.a w = lead E.d (E.a j) w := by
    refine le_antisymm ?_ (env_ge _ _ _ _)
    obtain ⟨i,hi⟩ := env_hit E.d E.a w
    exact hi.le.trans (le_of_tendsto_of_tendsto_of_frequently
      (E.rate_limit hw i) (E.rate_limit hw j) (E.wins_le hj i E.d))
  let q := fun x => E.g (atEnd x) / E.f j (atEnd x)
  have hq : Tendsto q (toward w) (𝓝 1) := by
    have hs := tendsto_finsetSum (f := fun i x => E.f i (atEnd x) / E.f j (atEnd x))
      (a := fun i => if i = j then (1:ℂ) else 0) Finset.univ (x := toward w) (by
        intro i _
        split
        · subst i
          apply tendsto_const_nhds.congr'
          filter_upwards [E.nonzero hw j] with x hx
          exact (div_self hx).symm
        · exact E.small_ratio hw hr hj i (by assumption))
    simpa [q,g,exponentialSum,Finset.sum_apply,Finset.sum_div,f] using! hs
  have hne : ∀ᶠ x in toward w, E.g (atEnd x) ≠ 0 := by
    filter_upwards [hq.eventually_ne one_ne_zero] with x hx
    exact fun hz => hx (by simp [q,hz])
  refine ⟨?_,hne⟩
  have hv := (E.rate_limit hw j).add ((scale_pow w E.pos).mul (hq.norm.log (by simp)))
  rw [zero_mul,add_zero,← hm] at hv
  apply hv.congr'
  filter_upwards [hne,E.nonzero hw j] with x hx hj'
  simp only [q,rate,growth,norm_div,Real.log_div (norm_ne_zero_iff.mpr hx)
    (norm_ne_zero_iff.mpr hj')]
  ring
end EndData
end EAC.ResultI
end
