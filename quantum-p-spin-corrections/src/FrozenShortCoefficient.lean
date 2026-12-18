module

public import FrozenAsymMoment
public import Paper3.Target

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Paper3.FrozenShort
open Paper3.UnfrozenUpper

theorem asym_moment_eventual {L Γ lam ap δ c eta eps : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (hlam : L/2<lam) (ha : 0<ap) (hδ : 0<δ) (hδ' : δ<1) (hη : 0<eta)
    (hsmall : ap*L+eta≤lam) (hc : 0<c) (heps : 0<eps) (B : ℕ → Set ℝ)
    (hB : ∀ p, MeasurableSet (B p)) (hBL : ∀ p, B p⊆Icc 0 L)
    (hw : Tendsto (fun p => volume.real (B p)) atTop (𝓝 0))
    (q : ℕ → ℝ)
    (hq : ∀ᶠ p : ℕ in atTop,
        q p ≤ Real.log (asymMoment L Γ p lam (B p))-c*volume.real (B p)) :
    ∀ᶠ p : ℕ in atTop, (p:ℝ)*q p ≤ Γ^2/(ap*(1-δ))+eps := by
  let E (p : ℕ) := Real.cosh (L*Γ)*Real.exp (-((p:ℝ)*(eta*(lam-L/2))))
  have hrate : 0 < eta*(lam-L/2) := mul_pos hη (sub_pos.mpr hlam)
  have htail : Tendsto (fun p : ℕ => (p:ℝ)*E p) atTop (𝓝 0) := by
    have hz := (exp_scaled_atTop (eta*(lam-L/2)) hrate).const_mul (Real.cosh (L*Γ))
    simpa [E,mul_left_comm,mul_assoc] using hz
  have hsym : ∀ᶠ p : ℕ in atTop, q p-E p ≤
      Real.log (occMoment L Γ ((p:ℝ)*ap) (B p))-c*volume.real (B p) := by
    filter_upwards [hq] with p h
    have hh := asym_cost_log_bound hL hΓ (Nat.cast_nonneg p) hlam ha.le hη hsmall (B p)
    dsimp [E]
    linarith
  have h := physical_moment_eventual hL hΓ ha hδ hδ' hc (half_pos heps) B hB hBL hw
    (fun p => q p-E p) hsym
  filter_upwards [h,htail.eventually_lt_const (half_pos heps)] with p h₁ h₂
  nlinarith

/-- Exact frozen coefficient conditional on the source's entropy bound for the
    λ-penalty. No marked/deletion Palm asymptotic is an input. -/
theorem strict_short_coefficient {L Γ θ : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (hθ : 1/2<θ) (hθ' : θ≤1) (q : ℕ → ℝ)
    (h : ∀ lam : ℝ, L/2<lam → lam<θ*L →
      ∃ c : ℝ, 0<c ∧ ∃ B : ℕ → Set ℝ,
        (∀ p, MeasurableSet (B p)) ∧ (∀ p, B p⊆Icc 0 L) ∧
        Tendsto (fun p=>volume.real (B p)) atTop (𝓝 0) ∧
        ∀ᶠ p : ℕ in atTop, q p ≤ Real.log (asymMoment L Γ p lam (B p))-c*volume.real (B p)) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ p : ℕ in atTop, (p:ℝ)*q p ≤ Γ^2/θ+eps := by
  intro eps heps
  have hθ0 : 0<θ := by linarith
  let P := Γ^2/θ+eps/2
  have hP : 0<P := by dsimp [P]; positivity
  let r := Γ^2/P
  have hr : 0≤r := by dsimp [r]; positivity
  have hrθ : r<θ := by
    apply (div_lt_iff₀ hP).2
    have he : θ*P = Γ^2+θ*eps/2 := by dsimp [P]; field_simp
    rw [he]
    have hh : 0<θ*eps/2 := by positivity
    linarith
  let ap := (r+θ)/2
  have ha0 : 0<ap := half_pos (add_pos_of_nonneg_of_pos hr hθ0)
  have haθ : ap<θ := by dsimp [ap]; linarith
  have hra : r<ap := by dsimp [ap]; linarith
  let δ := (ap-r)/(2*ap)
  have hd : 0<δ := div_pos (sub_pos.mpr hra) (by positivity)
  have hd' : δ<1 := (div_lt_one (by positivity : 0<2*ap)).2 (by linarith)
  let top := max (L/2) (ap*L)
  have htop : top<θ*L := max_lt
    (by nlinarith [mul_lt_mul_of_pos_right hθ hL]) (mul_lt_mul_of_pos_right haθ hL)
  let lam := (top+θ*L)/2
  have hl : top<lam := by dsimp [lam]; linarith
  have hlu : lam<θ*L := by dsimp [lam]; linarith
  have hlam : L/2<lam := (le_max_left (L/2) (ap*L)).trans_lt hl
  let eta := (lam-ap*L)/2
  have he : 0<eta := half_pos (sub_pos.mpr ((le_max_right (L/2) (ap*L)).trans_lt hl))
  have hsmall : ap*L+eta≤lam := by dsimp [eta] at he ⊢; linarith
  have hcoeff : Γ^2/(ap*(1-δ))≤P := by
    have hid : ap*(1-δ) = (ap+r)/2 := by
      dsimp [δ]
      field_simp [ha0.ne']
      <;> ring
    rw [hid]
    have hRP : r*P=Γ^2 := by dsimp [r]; field_simp
    apply (div_le_iff₀ (half_pos (add_pos_of_pos_of_nonneg ha0 hr))).2
    nlinarith [mul_le_mul_of_nonneg_right hra.le hP.le]
  obtain ⟨c,hc,B,hB,hBL,hw,hq⟩ := h lam hlam hlu
  filter_upwards [asym_moment_eventual hL hΓ hlam ha0 hd hd' he hsmall hc (half_pos heps)
    B hB hBL hw q hq] with p hp
  dsimp [P] at hcoeff
  linarith

theorem shorter_circle_whole_coefficient {L Γ : ℝ}
    (hL : 2*a<L) (hL' : L<4*a) (hΓ : 0≤Γ) (W q : ℕ → ℝ)
    (hfrac : ∀ᶠ p : ℕ in atTop, W p ≤ (1/(2*a/L)-1)*Real.log 2 + (2*a/L)*L^2/4+q p)
    (h : ∀ lam : ℝ, L/2<lam → lam<(2*a/L)*L →
      ∃ c : ℝ, 0<c ∧ ∃ B : ℕ → Set ℝ,
        (∀ p, MeasurableSet (B p)) ∧ (∀ p, B p⊆Icc 0 L) ∧
        Tendsto (fun p=>volume.real (B p)) atTop (𝓝 0) ∧
        ∀ᶠ p : ℕ in atTop, q p ≤ Real.log (asymMoment L Γ p lam (B p))-c*volume.real (B p)) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ p : ℕ in atTop,
      (p:ℝ)*(W p-(L*a-Real.log 2)) ≤ frozen1 L Γ+eps := by
  have hL0 : 0<L := by linarith [a_pos]
  let θ := 2*a/L
  have hθ : 1/2<θ := (lt_div_iff₀ hL0).mpr (by linarith)
  have hθ' : θ≤1 := (div_le_one hL0).mpr hL.le
  have hbase : (1/θ-1)*Real.log 2+θ*L^2/4=L*a-Real.log 2 := by
    unfold θ
    rw [← a_sq]
    field_simp [a_pos.ne',hL0.ne']
    <;> ring
  have hc : Γ^2/θ=frozen1 L Γ := by
    unfold θ frozen1
    field_simp [a_pos.ne',hL0.ne']
  intro eps heps
  filter_upwards [hfrac,strict_short_coefficient hL0 hΓ hθ hθ' q h eps heps] with p hf hq
  change W p ≤ (1/θ-1)*Real.log 2+θ*L^2/4+q p at hf
  rw [hbase] at hf
  rw [← hc]
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by linarith)) (Nat.cast_nonneg p)).trans hq

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.strict_short_coefficient
#print axioms Paper3.FrozenShort.shorter_circle_whole_coefficient
