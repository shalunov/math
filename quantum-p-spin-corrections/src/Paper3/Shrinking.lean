module

public import Paper3.PhaseBounds
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist

def Shrinks (b : ℕ → ℝ) : Prop :=
  Antitone b ∧ Tendsto b atTop (𝓝 0) ∧ ∀ p, 0 < b p ∧ 1/Real.sqrt p ≤ b p

theorem diagonal {P : ℕ → ℝ → Prop} (h : ∀ b : ℝ, 0 < b → ∀ᶠ p in atTop, P p b) :
    ∃ b, Shrinks b ∧ ∀ᶠ p in atTop, P p (b p) := by
  let r (j : ℕ) : ℝ := 1/(j+1:ℝ)
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  choose N hN using fun j => eventually_atTop.1 (h _ (hr j))
  let Q (p j : ℕ) := N j ≤ p ∧ N 0 ≤ p ∧ (j+1)^2 ≤ p
  let m (p : ℕ) := Nat.findGreatest (Q p) p
  have hm : Monotone m := fun _ _ hab => Nat.findGreatest_mono
    (fun _ hq => ⟨hq.1.trans hab,hq.2.1.trans hab,hq.2.2.trans hab⟩) hab
  have ht : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop (N 0),eventually_ge_atTop j,eventually_ge_atTop (N j),eventually_ge_atTop ((j+1)^2)]
      with p hz hj h₁ h₂
    exact Nat.le_findGreatest (P:=Q p) hj ⟨h₁,hz,h₂⟩
  have hq (p : ℕ) (hp : N 0 ≤ p) (hp' : 1 ≤ p) : Q p (m p) :=
    Nat.findGreatest_spec (P:=Q p) (Nat.zero_le _) ⟨hp,hp,by simpa using hp'⟩
  refine ⟨fun p => r (m p),⟨?_,tendsto_one_div_add_atTop_nhds_zero_nat.comp ht,?_⟩,?_⟩
  · exact fun i j hij => one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (hm hij)) _)
  · intro p
    refine ⟨hr _,?_⟩
    by_cases hp : 1 ≤ p
    · apply one_div_le_one_div_of_le (by positivity)
      apply (Real.le_sqrt (by positivity) (by positivity)).2
      by_cases ha : N 0 ≤ p
      · exact_mod_cast (hq p ha hp).2.2
      have he : m p = 0 := by
        by_contra hh
        have hs := Nat.findGreatest_of_ne_zero (P:=Q p) (n:=p) rfl hh
        exact ha hs.2.1
      rw [he]
      norm_num
      exact_mod_cast hp
    have he : p = 0 := by omega
    simp only [he,Nat.cast_zero,Real.sqrt_zero,div_zero]
    exact (hr _).le
  filter_upwards [eventually_ge_atTop (N 0),eventually_ge_atTop 1] with p hp hp'
  exact hN _ p (hq p hp hp').1

theorem decay {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-(n*c))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hc))

theorem preserve {β Γ c : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (hc : 0 < c)
    {g : (n : ℕ) → Couplings n p} {E : (n : ℕ) → Set (Paths n)}
    (hm : ∀ n, MeasurableSet (E n))
    (h : ∀ᶠ n : ℕ in atTop, mass β Γ (g n) (E n) ≤ Real.exp (-(n*c))) :
    (∀ᶠ n in atTop, 0 < piece β Γ (g n) (E n)ᶜ) ∧
    Tendsto (fun n => Real.log (piece β Γ (g n) (E n)ᶜ)/n - sample β Γ (g n)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => mass β Γ (g n) (E n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (decay hc)
      (Eventually.of_forall fun n => div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)
        (Z_pos _ _ _).le) h
  have he : Tendsto (fun n => 1 - mass β Γ (g n) (E n)) atTop (𝓝 1) := by
    simpa using hl.const_sub 1
  have hi (n : ℕ) : piece β Γ (g n) (E n)ᶜ = (1-mass β Γ (g n) (E n))*Z β Γ (g n) := by
    rw [mass,sub_mul,one_mul,div_mul_cancel₀ _ (Z_pos _ _ _).ne']
    linarith [mass_partition hβ hΓ (g n) (hm n)]
  refine ⟨(he.eventually_const_lt zero_lt_one).mono fun n hn =>
    (hi n).symm ▸ mul_pos hn (Z_pos _ _ _),?_⟩
  have hu := ((he.log one_ne_zero).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply hu.congr'
  filter_upwards [he.eventually_const_lt zero_lt_one] with n hn
  rw [hi,Real.log_mul hn.ne' (Z_pos _ _ _).ne',sample,add_div,add_sub_cancel_right]

end Paper3.Cut
