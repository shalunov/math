module

public import OddVolume
public import Paper3.LocalizedUpper
public import Paper3.AuxGuard

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option linter.style.haveILetI false
namespace Paper3.UnfrozenVolume
open Paper3.Cut Paper3.Lap Paper3.RestrictedAnnealed

/-- The annealed mean is for the exact original retained set and Gaussian law. -/
def annealed (β Γ : ℝ) (p : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  ∫ g : Couplings n p, piece β Γ g (mobile n r)ᶜ ∂disorder n p

/-- Downstream interface for the clipping/calendar proof. Only a half-mean
lower bound is needed; the physical exponential lower bound is stronger. -/
structure NativeWitness (β Γ : ℝ) (p n : ℕ) (r C : ℝ) (W : Couplings n p → ℝ) : Prop where
  meas : Measurable W
  i1 : Integrable W (disorder n p)
  i2 : Integrable (fun g => (W g)^2) (disorder n p)
  dom : ∀ g, annealed β Γ p r n * W g ≤ piece β Γ g (mobile n r)ᶜ
  meanLB : (1:ℝ)/2 ≤ ∫ g, W g ∂disorder n p
  secondUB : (∫ g, (W g)^2 ∂disorder n p) ≤ ((n:ℝ)+1)*((n:ℝ)*C+2)^2

theorem poly_subexponential {C : ℝ} (hC : 0≤C) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)*((n:ℝ)*C+2)^2 ≤ Real.exp ((n:ℝ)*ε) := by
  let B := 2*(C+2)^2
  filter_upwards [eventually_ge_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (B*24/ε^4)] with n hn hBn
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 : 0≤(n:ℝ) := Nat.cast_nonneg n
  have h1 : (n:ℝ)+1≤2*(n:ℝ) := by linarith only [hn']
  have h2 : (n:ℝ)*C+2≤(n:ℝ)*(C+2) := by linarith only [hn']
  have h2n : 0≤(n:ℝ)*C+2 := by positivity
  have hB : B*24 ≤ (n:ℝ)*ε^4 := (div_le_iff₀ (by positivity)).mp hBn
  calc
    _ ≤ (2*(n:ℝ))*((n:ℝ)*(C+2))^2 :=
      mul_le_mul h1 (pow_le_pow_left₀ h2n h2 2) (sq_nonneg _) (by positivity)
    _ = B*(n:ℝ)^3 := by unfold B; ring
    _ ≤ ((n:ℝ)*ε)^4/24 := by
      apply (le_div_iff₀ (show (0:ℝ)<24 by norm_num)).mpr
      have he := mul_le_mul_of_nonneg_right hB (pow_nonneg hn0 3)
      convert he using 1 <;> ring
    _ ≤ _ := by simpa only [show ((Nat.factorial 4:ℕ):ℝ)=24 by norm_num [Nat.factorial]] using Real.pow_div_factorial_le_exp ((n:ℝ)*ε) (by positivity) 4

/-- Exact annealed exponential bounds for a positive first moment from
the original one-copy restricted Laplace formula at fixed order. -/
theorem exp_sandwich_of_log_limit {M : ℕ → ℝ} {A : ℝ}
    (hp : ∀ᶠ n : ℕ in atTop, 0<M n)
    (hM : Tendsto (fun n : ℕ => Real.log (M n)/n) atTop (𝓝 A)) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      Real.exp ((n:ℝ)*(A-ε)) ≤ M n ∧ M n ≤ Real.exp ((n:ℝ)*(A+ε)) := by
  intro ε hε
  filter_upwards [hp,eventually_gt_atTop (0:ℕ),
    hM.eventually_const_lt (sub_lt_self _ hε),hM.eventually_lt_const (lt_add_of_pos_right _ hε)]
    with n hpos hn hl hu
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hl' : (n:ℝ)*(A-ε) < Real.log (M n) := by
    rw [mul_comm]; exact (lt_div_iff₀ hnr).mp hl
  have hu' : Real.log (M n) < (n:ℝ)*(A+ε) := by
    rw [mul_comm]; exact (div_lt_iff₀ hnr).mp hu
  exact ⟨by simpa only [Real.exp_log hpos] using (Real.exp_lt_exp.2 hl').le,
    by simpa only [Real.exp_log hpos] using (Real.exp_lt_exp.2 hu').le⟩

/-- Pass5 one-copy Laplace rate, original sample concentration, and exact
distinct-index transfer; no order tends to infinity anywhere inside
this fixed-order theorem. -/
theorem fixed_unfrozen_volume {β Γ r C : ℝ} {p : ℕ} (hβ : 0<β) (hΓ : 0≤Γ)
    (hr : 0<r) (hC : 0≤C)
    (hloc : SamePressure β Γ p (fun n => (mobile n r)ᶜ))
    (hmass : ∀ n : ℕ, 0<n → 1≤(bareN n β Γ).real (mobile n r)ᶜ)
    (hW : ∀ᶠ n : ℕ in atTop, ∃ W : Couplings n p → ℝ, NativeWitness β Γ p n r C W) :
    Tendsto (fun n => pressure n p β Γ) atTop (𝓝 (sSup (shapeValues β Γ p r))) ∧
    Tendsto (fun n => Distinct.pressure n p β Γ) atTop (𝓝 (sSup (shapeValues β Γ p r))) := by
  classical
  let A := sSup (shapeValues β Γ p r)
  let E (n : ℕ) := (mobile n r)ᶜ
  let Z (n : ℕ) (g : Couplings n p) := piece β Γ g (E n)
  let N (n : ℕ) := (bareN n β Γ).restrict (E n)
  let M (n : ℕ) := annealed β Γ p r n
  let W (n : ℕ) : Couplings n p → ℝ :=
    if h : ∃ w, NativeWitness β Γ p n r C w then Classical.choose h else fun _ => 0
  let V (n : ℕ) (g : Couplings n p) := M n * W n g
  have hW' : ∀ᶠ n : ℕ in atTop, NativeWitness β Γ p n r C (W n) := hW.mono fun n hn => by
    simpa only [W,dif_pos hn] using Classical.choose_spec hn
  have hfin (n : ℕ) : IsFiniteMeasure (bareN n β Γ) :=
    ⟨by rw [bareN_mass n hβ.le hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hfin' (n : ℕ) : IsFiniteMeasure (N n) := by
    letI := hfin n
    dsimp [N]
    infer_instance
  have hmass' (n : ℕ) (hn : 0<n) : 0<(N n).real univ := by
    change 0 < ((bareN n β Γ).restrict (E n)).real univ
    rw [Measure.real_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,← Measure.real_def]
    exact zero_lt_one.trans_le (hmass n hn)
  have hZ0 (n : ℕ) (hn : 0<n) (g : Couplings n p) : 0<Z n g := by
    letI := hfin' n
    exact trace_positive (N n) (hmass' n hn) g hβ.le
  have hZi (n : ℕ) : Integrable (Z n) (disorder n p) := by
    letI := hfin' n
    exact (annealed_fubini (N n) p hβ.le).integral_prod_right
  have hM0 : ∀ᶠ n : ℕ in atTop, 0<M n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    letI := hfin' n
    change 0 < ∫ g : Couplings n p, pathTrace (N n) β g ∂disorder n p
    exact (Real.exp_pos _).trans_le (restricted_upper (N n) (hmass' n hn) p hβ.le)
  have hMR := exp_sandwich_of_log_limit (A:=A) hM0 (classical_laplace hβ hΓ p hr)
  have hV : ∀ᶠ n : ℕ in atTop, Measurable (V n) ∧ Integrable (V n) (disorder n p) ∧
      Integrable (fun g => (V n g)^2) (disorder n p) ∧ (∀ g, V n g ≤ Z n g) := by
    filter_upwards [hW'] with n hw
    refine ⟨hw.meas.const_mul _,hw.i1.const_mul _,?_,hw.dom⟩
    simpa only [V,mul_pow] using hw.i2.const_mul ((M n)^2)
  have hz : ∀ᶠ n : ℕ in atTop, (∀ g, 0 < Z n g) ∧ Integrable (Z n) (disorder n p) ∧
      Integrable (fun g => Real.log (Z n g)) (disorder n p) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    letI := hfin' n
    exact ⟨hZ0 n hn,hZi n,logTrace_int (N n) (hmass' n hn) p hβ.le⟩
  have hcent (n : ℕ) (hn : 0 < n) : High.centered (fun g => Real.log (Z n g)) β := by
    letI := hfin' n
    exact restriction_bound (N n) hn p hβ.le
  have hLower (ε : ℝ) (hε : 0<ε) : ∀ᶠ n : ℕ in atTop,
      Real.exp ((n:ℝ)*(A-ε)) ≤ ∫ g, V n g ∂disorder n p := by
    filter_upwards [hW', hMR (ε/2) (by positivity), hM0, exp_absorbs (ε/2) (by positivity) 2]
      with n hw hm hMp h2
    change _ ≤ ∫ g, M n * W n g ∂disorder n p
    rw [integral_const_mul]
    have hprod := mul_le_mul_of_nonneg_right h2 (Real.exp_pos ((n:ℝ)*(A-ε))).le
    have hc : Real.exp ((n:ℝ)*(ε/2)) * Real.exp ((n:ℝ)*(A-ε)) =
        Real.exp ((n:ℝ)*(A-ε/2)) := by rw [←Real.exp_add]; congr 1; ring
    rw [hc] at hprod
    calc
      _ ≤ M n * (1/2) := by linarith only [hm.1,hprod]
      _ ≤ _ := mul_le_mul_of_nonneg_left hw.meanLB hMp.le
  have hSecond (ε : ℝ) (hε : 0<ε) : ∀ᶠ n : ℕ in atTop,
      (∫ g, (V n g)^2 ∂disorder n p) ≤ Real.exp ((n:ℝ)*(2*A+ε)) := by
    filter_upwards [hW',hMR (ε/4) (by positivity),hM0,poly_subexponential hC (show 0<ε/2 by positivity)]
      with n hw hm hMp hp
    simp_rw [V,mul_pow]
    rw [integral_const_mul]
    calc
      _ ≤ M n^2 * (((n:ℝ)+1)*((n:ℝ)*C+2)^2) :=
        mul_le_mul_of_nonneg_left hw.secondUB (sq_nonneg _)
      _ ≤ (Real.exp ((n:ℝ)*(A+ε/4)))^2*Real.exp ((n:ℝ)*(ε/2)) :=
        mul_le_mul (pow_le_pow_left₀ hMp.le hm.2 2) hp (by positivity) (by positivity)
      _ = _ := by rw [←Real.exp_nat_mul,←Real.exp_add]; congr 1; push_cast; ring
  have hUpper (ε : ℝ) (hε : 0<ε) : ∀ᶠ n : ℕ in atTop,
      (∫ g, Z n g ∂disorder n p) ≤ Real.exp ((n:ℝ)*(A+ε)) :=
    (hMR ε hε).mono fun _ h => h.2
  have hRestr := restricted_volume_of_moments V Z hV hz hcent hLower hSecond hUpper
  exact full_volume_of_restricted hβ.le hΓ hloc hRestr

/-- Exact Pass6 `UnfrozenVolume` conclusion conditionally on the fixed-size
clipping/calendar witness. The guard is proved by the actual Pass5 entropy
bound uniformly at all sufficiently large p, of either parity. -/
theorem classical_eventual_volume_of_witnesses {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (hstrict : free β Γ < rem β) (hthermal : β < 2*a)
    (hW : ∀ p : ℕ, ∀ r δ : ℝ, 0<r → 0<δ →
      (∀ q ∈ Icc (0:ℝ) 1, ∀ k, 0≤k → k≤β^2*q^p/2 → High.cap β k δ≤High.rate q) →
      ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop, ∃ W : Couplings n p → ℝ, NativeWitness β Γ p n r C W) :
    ∀ᶠ p in atTop, volumeLimit β Γ p := by
  obtain ⟨b,hb,hloc⟩ := classical_pressure hβ hΓ.le hstrict
  obtain ⟨δ,hδ,hguard⟩ := High.auxiliary hβ hthermal
  filter_upwards [hloc,hguard] with p hl hg
  obtain ⟨C,hC,hp⟩ := hW p (b p) δ (hb.2.2 p).1 hδ
    (fun q hq k hk hku => (hg q hq k hk hku).1)
  exact ⟨_,(fixed_unfrozen_volume hβ hΓ.le (hb.2.2 p).1 hC hl.1 hl.2.2 hp).1⟩


/-- Finite clipping often supplies the stronger first mean (1-e^{-nc}).
This adapter retains exactly that mean and only discards its exponentially
small deficit after the parameters and order have been fixed. -/
theorem witnesses_from_clipping {β Γ r C c : ℝ} {p : ℕ} (hc : 0<c)
    (hClip : ∀ᶠ n : ℕ in atTop, ∃ W : Couplings n p → ℝ,
      Measurable W ∧ Integrable W (disorder n p) ∧
      Integrable (fun g => (W g)^2) (disorder n p) ∧
      (∀ g, annealed β Γ p r n * W g ≤ piece β Γ g (mobile n r)ᶜ) ∧
      1 - Real.exp (-(n*c)) ≤ (∫ g, W g ∂disorder n p) ∧
      (∫ g, (W g)^2 ∂disorder n p) ≤ ((n:ℝ)+1)*((n:ℝ)*C+2)^2) :
    ∀ᶠ n : ℕ in atTop, ∃ W : Couplings n p → ℝ, NativeWitness β Γ p n r C W := by
  filter_upwards [hClip,(Cut.decay hc).eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn hsmall
  obtain ⟨W,hm,hi,hii,hd,hmean,hs⟩ := hn
  exact ⟨W,hm,hi,hii,hd,by linarith only [hmean,hsmall],hs⟩

/-- Plug-in from the normalized finite clipped witness with its exact
annealed first moment. Conclusions are limits at fixed p, eventually
in p on the strict unfrozen branch. -/
theorem classical_eventual_volume_of_clipping {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (hstrict : free β Γ < rem β) (hthermal : β < 2*a)
    (hClip : ∀ p : ℕ, ∀ r δ : ℝ, 0<r → 0<δ →
      (∀ q ∈ Icc (0:ℝ) 1, ∀ k, 0≤k → k≤β^2*q^p/2 → High.cap β k δ≤High.rate q) →
      ∃ C c : ℝ, 0≤C ∧ 0<c ∧ ∀ᶠ n : ℕ in atTop, ∃ W : Couplings n p → ℝ,
        Measurable W ∧ Integrable W (disorder n p) ∧
        Integrable (fun g => (W g)^2) (disorder n p) ∧
        (∀ g, annealed β Γ p r n * W g ≤ piece β Γ g (mobile n r)ᶜ) ∧
        1 - Real.exp (-(n*c)) ≤ (∫ g, W g ∂disorder n p) ∧
        (∫ g, (W g)^2 ∂disorder n p) ≤ ((n:ℝ)+1)*((n:ℝ)*C+2)^2) :
    ∀ᶠ p in atTop, volumeLimit β Γ p := by
  apply classical_eventual_volume_of_witnesses hβ hΓ hstrict hthermal
  intro p r δ hr hδ hg
  obtain ⟨C,c,hC,hc,hw⟩ := hClip p r δ hr hδ hg
  exact ⟨C,hC,witnesses_from_clipping hc hw⟩

end Paper3.UnfrozenVolume
#print axioms Paper3.UnfrozenVolume.poly_subexponential
#print axioms Paper3.UnfrozenVolume.exp_sandwich_of_log_limit
#print axioms Paper3.UnfrozenVolume.fixed_unfrozen_volume
#print axioms Paper3.UnfrozenVolume.classical_eventual_volume_of_witnesses

#print axioms Paper3.UnfrozenVolume.witnesses_from_clipping
#print axioms Paper3.UnfrozenVolume.classical_eventual_volume_of_clipping
