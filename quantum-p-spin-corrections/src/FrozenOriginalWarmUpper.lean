module

public import FrozenSectorBound
public import FrozenCropLocalization

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped Classical ENNReal Topology
namespace Paper3.FrozenFraction
open Paper3.FrozenShort Paper3.Lap Paper3.Interp Paper3.Thermo Paper3.Cut
variable {L Γ θ d e e' : ℝ} {p : ℕ}

theorem crop_finite_fraction (hp : 0<p) (hL : 0<L) (hΓ : 0≤Γ) (hθ : 0<θ) (hθ' : θ≤1)
    (hd : d≤1/2) (he : e<e') {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 0<n →
      let E := OpenGlue.warmFeatureCrop (n:=n) p L d e
      Integrable (fun g : Couplings n p=>(piece L Γ g E)^θ) (disorder n p) ∧
      (∫ g,(piece L Γ g E)^θ ∂disorder n p)≤
        C*Real.exp ((n:ℝ)*((1-θ)*Real.log 2+
          θ*(θ*L^2/4+sSup (frozenValues L Γ p θ d e')+ε))) := by
  obtain ⟨C,hC,h₀⟩ := sector_finite_bound hp hL hΓ hθ hθ' hd he hε
  refine ⟨C,hC,?_⟩
  intro n hn
  let E := OpenGlue.warmFeatureCrop (n:=n) p L d e
  let M := (shapeLaw L Γ).real univ
  let T : Couplings n p→ℝ := fun g=>∑ y : Spin n,normSector L Γ g E y
  let A := (M/2)^n
  have hM : 0<M := by unfold M; rw [shape_mass hL.le hΓ]; exact Real.cosh_pos _
  have hA : 0<A := by positivity
  have ht (g : Couplings n p) : piece L Γ g E=A*T g := by
    rw [warm_crop_sector_split hn p hL hΓ g d e]
    simp_rw [normalize_sector hL.le hΓ,← Finset.mul_sum]
    simp only [A,T,E,M,div_eq_mul_inv,mul_pow,one_mul]
    ring
  have hj (g : Couplings n p) : (piece L Γ g E)^θ=A^θ*(T g)^θ := by
    rw [ht,Real.mul_rpow hA.le (Finset.sum_nonneg (fun y _=>normSector_nn g E y))]
  have hi (y : Spin n) := (h₀ n hn y).1
  have hu := (rpow_cover (ι:=Spin n) (m:=disorder n p) hθ hθ'
    (Z:=T) (F:=fun y g=>normSector L Γ g E y)
    (Finset.measurable_sum _ (fun y _=>normSector_meas hL.le hΓ E y))
    (fun g=>Finset.sum_nonneg (fun y _=>normSector_nn g E y))
    (fun y g=>normSector_nn g E y) (fun _=>le_rfl) hi (fun y=>(h₀ n hn y).2))
  change Integrable (fun g : Couplings n p=>(piece L Γ g E)^θ) (disorder n p) ∧
    (∫ g,(piece L Γ g E)^θ ∂disorder n p)≤_
  simp_rw [hj]
  refine ⟨hu.1.const_mul _,?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hu.2 (Real.rpow_nonneg hA.le _)).trans_eq ?_
  rw [card_spin,Nat.cast_pow,Nat.cast_ofNat]
  have ha : A^θ = Real.exp ((n:ℝ)*θ*(Real.log M-Real.log 2)) := by
    unfold A
    rw [← Real.exp_log (div_pos hM (by norm_num : (0:ℝ)<2)),← Real.exp_nat_mul,
      ← Real.exp_mul,Real.log_div hM.ne' (by norm_num)]
    congr 1
    ring
  rw [ha,show (2:ℝ)^n=Real.exp ((n:ℝ)*Real.log 2) by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]]
  unfold normalizedScore M
  rw [show Real.exp ((n:ℝ)*θ*(Real.log ((shapeLaw L Γ).real univ)-Real.log 2)) *
      (Real.exp ((n:ℝ)*Real.log 2) *
        (C*Real.exp ((n:ℝ)*θ*(θ*L^2/4+sSup (frozenValues L Γ p θ d e')-
          Real.log ((shapeLaw L Γ).real univ)+ε)))) =
      C*(Real.exp ((n:ℝ)*θ*(Real.log ((shapeLaw L Γ).real univ)-Real.log 2)) *
        Real.exp ((n:ℝ)*Real.log 2) *
        Real.exp ((n:ℝ)*θ*(θ*L^2/4+sSup (frozenValues L Γ p θ d e')-
          Real.log ((shapeLaw L Γ).real univ)+ε))) by ring,← Real.exp_add,← Real.exp_add]
  congr 2
  ring

/-- N first, p fixed. Exact source fractional upper for a closed
    physical crop, allowing arbitrary strict slack only in the
    comparison variational energy cut. No optimizer or large-order
    theorem is assumed here. -/
theorem crop_limsup_le (hp : 0<p) (hL : 0<L) (hΓ : 0≤Γ)
    (hθ : 0<θ) (hθ' : θ≤1) (hd₀ : 0≤d) (hd : d≤1/2)
    (he₀ : 0≤e) (he : e<e') :
    limsup (fun n=>restricted n p L Γ (OpenGlue.warmFeatureCrop p L d e)) atTop ≤
      (θ⁻¹-1)*Real.log 2+θ*L^2/4+sSup (frozenValues L Γ p θ d e') := by
  let B := (θ⁻¹-1)*Real.log 2+θ*L^2/4+sSup (frozenValues L Γ p θ d e')
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  change B<t at ht
  let ε := (t-B)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  obtain ⟨C,hC,hfinite⟩ := crop_finite_fraction hp hL hΓ hθ hθ' hd he hε
  have hall (n : ℕ) (hn : 0<n) :
      restricted n p L Γ (OpenGlue.warmFeatureCrop p L d e) ≤ B+ε+Real.log C/((n:ℝ)*θ) := by
    obtain ⟨hpos,hlog,_,_⟩ := warm_crop_log_controls (p:=p) hn hL hΓ hd₀ he₀
    obtain ⟨hi,hu⟩ := hfinite n hn
    have hB : 0<C*Real.exp ((n:ℝ)*((1-θ)*Real.log 2+
        θ*(θ*L^2/4+sSup (frozenValues L Γ p θ d e')+ε))) := mul_pos hC (Real.exp_pos _)
    have hlo := log_from_fraction hθ hB hpos hlog hi hu
    have heq : (n:ℝ)*((1-θ)*Real.log 2+θ*(θ*L^2/4+sSup (frozenValues L Γ p θ d e')+ε)) =
      (n:ℝ)*θ*(B+ε) := by
      unfold B
      field_simp [hθ.ne']; ring
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp,heq] at hlo
    unfold restricted
    apply (div_le_iff₀ (show (0:ℝ)<n by positivity)).2
    apply (le_trans hlo)
    (field_simp [hθ.ne',show (n:ℝ)≠0 by positivity]; ring_nf; linarith)
  have hBdd : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ=>restricted n p L Γ (OpenGlue.warmFeatureCrop p L d e)) :=
    (crop_upper_bounded p hL hΓ hd₀ he₀).2
  apply limsup_le_of_le hBdd.isCoboundedUnder_le
  have ht' : Tendsto (fun n : ℕ=>Real.log C/((n:ℝ)*θ)) atTop (𝓝 0) := by
    simp_rw [div_mul_eq_div_div_swap]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht'.eventually_lt_const hε] with n hn he'
  exact (hall n hn).trans (by dsimp [ε] at he' ⊢; linarith)

/-- Exact shorter-circle coefficient for the literal original finite
    closed crop at its original cutoffs. The enlarged cutoff occurs
    only inside the reference density supremum and tends to zero. -/
theorem actual_shorter_circle_upper {L Γ : ℝ} (hL : 2*a<L) (hL' : L<4*a)
    (hΓ : 0≤Γ) (d e : ℕ→ℝ) (hd : ∀ p,0≤d p) (he : ∀ p,0≤e p)
    (hd0 : Tendsto d atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ p : ℕ in atTop,
      (p:ℝ)*(cropUpper L Γ (d p) (e p) p-(L*a-Real.log 2))≤frozen1 L Γ+ε := by
  let θ := 2*a/L
  let e' (p : ℕ) := e p+1/((p:ℝ)+1)
  have he₁ (p : ℕ) : 0≤e' p := by unfold e'; positivity [he p]
  have hE : Tendsto e' atTop (𝓝 0) := by
    have hh : Tendsto (fun p : ℕ=>1/((p:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)
    simpa [e'] using he0.add hh
  have hL₀ : 0<L := by linarith [a_pos]
  have hθ : 0<θ := by unfold θ; positivity [a_pos]
  have hθ' : θ≤1 := (div_le_one hL₀).mpr hL.le
  have hn : (θ⁻¹-1)*Real.log 2+θ*L^2/4=L*a-Real.log 2 := by
    rw [← a_sq]
    unfold θ
    field_simp [hL₀.ne',a_pos.ne']
    ring
  apply shorter_circle_pressure_from_closed_sup hL hL' hΓ _ d e' hd he₁ hd0 hE
  filter_upwards [eventually_gt_atTop 0, hd0.eventually_le_const (show 0<(1:ℝ)/2 by norm_num)] with p hp hdp
  have hlt : e p<e' p := by unfold e'; linarith [show 0<1/((p:ℝ)+1) by positivity]
  have hV := crop_limsup_le hp hL₀ hΓ hθ hθ' (hd p) hdp (he p) hlt
  unfold cropUpper cropPressure
  rw [← hn]
  exact hV

#print axioms actual_shorter_circle_upper

#print axioms crop_limsup_le
end Paper3.FrozenFraction

