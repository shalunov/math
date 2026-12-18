module

public import Paper3.Uniform
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
variable {β u δ V : ℝ}

def clip (V u δ : ℝ) := u - 2*(max (u-δ) 0)^2/(V+2*u)
def cap (β u δ : ℝ) := min u (β^2*u/(β^2+2*u)+2*δ)
def margin (β : ℝ) := β^2/(4*a^2)

theorem clipping (hβ : 0 < β) (hV : 0 ≤ V) (hv : V ≤ β^2) (hu : 0 ≤ u) (hd : 0 ≤ δ) :
    clip V u δ ≤ cap β u δ := by
  unfold clip cap
  refine le_min (sub_le_self _ (by positivity)) ?_
  rcases hu.eq_or_lt with hu|hu
  · rw [← hu,max_eq_right (by linarith : 0-δ ≤ 0)]; simp; linarith
  have h : 2*(max (u-δ) 0)^2/(β^2+2*u) ≤ 2*(max (u-δ) 0)^2/(V+2*u) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  apply le_trans (sub_le_sub le_rfl h)
  rw [sub_le_iff_le_add,add_right_comm,← add_div,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  have he : 0 ≤ β^2*δ := by positivity
  rcases le_total (u-δ) 0 with h|h
  · rw [max_eq_right h]; nlinarith [mul_nonneg hu.le (sub_nonneg.mpr (show u ≤ δ by linarith))]
  rw [max_eq_left h]; nlinarith [sq_nonneg δ]

theorem raw_small (hp : 10 ≤ p) (hβ : 0 < β) (hb : β < 2*a)
    (hr : 0 ≤ r) (hs : r ≤ 1/2) : β^2*r^p/2 ≤ r^2/2 := by
  have hx : r^(p-2) ≤ (1/2:ℝ)^2 :=
    (pow_le_pow_left₀ hr hs (p-2)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have ha : a^2 < 1 := by rw [a_sq]; linarith [Real.log_two_lt_d9]
  have he := mul_le_mul (show β^2 ≤ 4 by nlinarith [a_pos]) hx (by positivity) (by norm_num)
  have hh : β^2*r^(p-2) ≤ 1 := by linarith
  rw [show r^p = r^(p-2)*r^2 by rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ p)]]
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg r)]

theorem scaled (hp : Ready p) (hβ : 0 < β) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hu : 0 ≤ u) (he : u ≤ β^2*r^p/2) :
    β^2*u/(β^2+2*u) ≤ margin β * (rate r + err p) := by
  have hn := hr.1
  have ha := a_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp.estimates hr).2
    (show 0 ≤ margin β by unfold margin; positivity))
  unfold margin cost
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg β)]

theorem slack (hβ : 0 < β) (hb : β < 2*a) : 0 < margin β ∧ margin β < 1 := by
  have ha := a_pos
  unfold margin
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by nlinarith)⟩

theorem auxiliary (hβ : 0 < β) (hb : β < 2*a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, ∀ r ∈ Set.Icc (0:ℝ) 1,
      ∀ u : ℝ, 0 ≤ u → u ≤ β^2*r^p/2 →
        cap β u δ ≤ rate r ∧ (1/2 ≤ r → cap β u δ < rate r) := by
  obtain ⟨hm,hl⟩ := slack hβ hb
  let δ := (1-margin β)/32
  have hd : 0 < δ := by unfold δ; linarith
  refine ⟨δ,hd,?_⟩
  filter_upwards [ready,err_zero.eventually_lt_const hd] with p hp he
  intro r hr u hu h
  have h₁ (hs : 1/2 ≤ r) : cap β u δ < rate r := by
    apply lt_of_le_of_lt (min_le_right _ _)
    have hx : 1/8 ≤ rate r := by nlinarith [quadratic hr]
    have hy := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hl.le)
    have hz := mul_le_mul_of_nonneg_right hl.le (err_pos p).le
    unfold δ at *
    linarith [scaled hp hβ hr hu h]
  refine ⟨?_,h₁⟩
  rcases le_total (1/2:ℝ) r with hs|hs
  · exact (h₁ hs).le
  exact (min_le_left _ _).trans (h.trans ((raw_small hp.order hβ hb hr.1 hs).trans (quadratic hr)))
end Paper3.High
