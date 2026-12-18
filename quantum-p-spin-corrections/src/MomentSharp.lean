module

public import MomentLimit

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Paper3.UnfrozenUpper

/-- The ultimate coefficient upper bound after the two fixed cutoffs
    have been released. The remaining pressure/entropy bridge is
    expressed by the exact near-maximizer inequality in `h`; that
    bridge must come from the original-n-first restricted proof. -/
theorem strict_unfrozen_upper_coefficient {L Γ : ℝ}
    (hL : 0<L) (hΓ : 0≤Γ) (q : ℕ → ℝ)
    (h : ∀ a : ℝ, 0<a → a<1 →
      ∃ c : ℝ, 0<c ∧ ∃ B : ℕ → Set ℝ,
        (∀ p, MeasurableSet (B p)) ∧ (∀ p, B p⊆Icc 0 L) ∧
        Tendsto (fun p=>volume.real (B p)) atTop (𝓝 0) ∧
        ∀ᶠ p : ℕ in atTop, q p≤Real.log (occMoment L Γ (p*a) (B p))-c*volume.real (B p)) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ p : ℕ in atTop, (p:ℝ)*q p≤Γ^2+eps := by
  intro eps hε
  let P := Γ^2+eps/2
  have hP : 0<P := by dsimp [P]; positivity
  let r := Γ^2/P
  have hr : 0≤r := by dsimp [r]; positivity
  have hr1 : r<1 := (div_lt_one hP).2 (by dsimp [P]; linarith)
  let a := (1+r)/2
  have ha0 : 0<a := by dsimp [a]; positivity
  have ha1 : a<1 := by dsimp [a]; linarith
  let delta := 1-a
  have hd0 : 0<delta := by dsimp [delta]; linarith
  have hd1 : delta<1 := by dsimp [delta]; linarith
  have ha2 : r ≤ a^2 := by dsimp [a]; nlinarith [sq_nonneg (1-r)]
  have hcoeff : Γ^2/(a*(1-delta))≤P := by
    have h := mul_le_mul_of_nonneg_right ha2 hP.le
    have hrP : r*P=Γ^2 := by dsimp [r]; field_simp
    rw [hrP] at h
    apply (div_le_iff₀ (show 0<a*(1-delta) by positivity)).2
    dsimp [delta]; linarith [show P*(a*(1-(1-a)))=a^2*P by ring]
  obtain ⟨c,hc,B,hB,hBL,hw,hq⟩ := h a ha0 ha1
  filter_upwards [physical_moment_eventual hL hΓ ha0 hd0 hd1 hc
    (show 0<eps/2 by positivity) B hB hBL hw q hq] with p hp
  dsimp [P] at hcoeff
  linarith

end Paper3.UnfrozenUpper
